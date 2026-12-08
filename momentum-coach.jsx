import { useState, useEffect, useRef, useMemo } from "react";

// ====== モメンタム計算 ======
const ALPHA = 0.72;
const M_MIN = -5, M_MAX = 5;
const CANDIDATE_THRESHOLD = 2.2;
const LOCAL_ALERT_THRESHOLD = 3.4;
const SET_TARGET = 25; // デフォルトの先取点数(セットごとに15点制などへ変更可能)
const WIN_BY = 2;
const MAX_TIMEOUTS = 2;
const MAX_SUBS = 6; // 1セットあたりの選手交代回数の上限(公式ルール)

// ====== ポジション構成(両チーム共通) ======
const POSITIONS = ["レフト", "レフト", "ライト", "セッター", "センター", "センター"];
const defaultRoster = () => ({
  us: POSITIONS.map((pos, i) => ({ pos, name: `選手${"ABCDEF"[i]}`, no: "" })),
  them: POSITIONS.map((pos, i) => ({ pos, name: `相手${"ABCDEF"[i]}`, no: "" })),
});
const defaultBench = () => ({ us: [], them: [] }); // 控え選手(事前登録) {name, no}
// ★選手名の表示: 背番号があれば「#12 名前」、無ければ名前のみ
const pName = p => p ? (p.no ? (p.name ? `#${p.no} ${p.name}` : `#${p.no}`) : (p.name || "選手")) : "?";
// ★名簿の保存/読込(自チームのみ端末に保存 → 次回も使い回せる)
const ROSTER_KEY = "vbmc_roster_v1";
function loadSavedRoster() { try { return JSON.parse(localStorage.getItem(ROSTER_KEY)); } catch { return null; } }
// ★対角ルール: P1-P4 / P2-P5 / P3-P6 が対角(レフト⇔レフト、センター⇔センター、セッター⇔ライト)
// P1=レフトA(0), P2=セッターD(3), P3=センターE(4), P4=レフトB(1), P5=ライトC(2), P6=センターF(5)
const DIAGONAL_LINEUP = [0, 3, 4, 1, 2, 5];
const defaultLineup = () => ({ us: [...DIAGONAL_LINEUP], them: [...DIAGONAL_LINEUP] });
// ★リベロ: チームごとに最大2名登録。コート6人のローテ(lineup/rot)には含めず、後衛守備位置(P5/P6)の
// 実選手を表示上だけ差し替える「オーバーレイ」として扱う。前衛ローテ・サーブ(P1)時は自動で実選手に戻る。
// ルーティンな出入りでデータを汚さないため、ログ・モメンタム・交代学習には一切記録しない(プレー実行者としてのみ名前が残る)。
const defaultLiberos = () => ({ us: [], them: [] });

const PLAYS = {
  win: [
    { id: "spike", label: "スパイク", emoji: "💥", w: 1.0 },
    { id: "ace", label: "サービスエース", emoji: "🎯", w: 2.0, autoServer: "us" },
    { id: "block", label: "ブロック", emoji: "🧱", w: 1.5 },
    { id: "oppErr", label: "相手エラー", emoji: "🎁", w: 0.5 },
  ],
  lose: [
    { id: "hitBy", label: "被スパイク", emoji: "🔻", w: 1.0 },
    { id: "aceBy", label: "被サーブ", emoji: "⚡", w: 1.5, autoServer: "them" },
    { id: "blockBy", label: "被ブロック", emoji: "🚧", w: 1.2 },
    { id: "ownErr", label: "自滅エラー", emoji: "😱", w: 1.8 },
  ],
};

function targetTeamFor(pending) {
  if (pending.e === 1) return pending.play === "相手エラー" ? "them" : "us";
  return pending.play === "自滅エラー" ? "us" : "them";
}
const tKey = t => `${t.team}-${t.idx}`;

// ====== ローテーション追跡(サイドアウト制) ======
function deriveRotation(log, firstServe) {
  let serving = firstServe, us = 0, them = 0;
  for (const r of log) {
    if (r.type !== "rally") continue;
    if (r.e === 1 && serving === "them") { us++; serving = "us"; }
    else if (r.e === -1 && serving === "us") { them++; serving = "them"; }
  }
  return { serving, us, them };
}

function momentumSeries(log, toFactor = 0.45) {
  let m = 0; const series = [0];
  for (const r of log) {
    if (r.type === "timeout") m *= toFactor;
    else if (r.type === "rally") m = ALPHA * m + r.w * r.e;
    series.push(m); // 交代などその他のイベントはモメンタム不変
  }
  return series;
}

function setWinner(us, them, target = SET_TARGET) {
  if (us >= target && us - them >= WIN_BY) return "us";
  if (them >= target && them - us >= WIN_BY) return "them";
  return null;
}

// ====== ★勝率予測エンジン(モンテカルロ・シミュレーション) ======
// 現スコア・モメンタム・サーブ権から残りのセット展開を300回シミュレートし、セット獲得確率を推定する。
// サーブ側/レシーブ側の得点率(サイドアウト率)は学習データがあればそれを使う。
// モメンタムの影響は平均回帰させる(勢いは永続しないという仮定)。研究上はこの仮定自体が検証対象。
function winProbSim(us, them, m, serving = "us", lp = null, target = SET_TARGET) {
  const w = setWinner(us, them, target);
  if (w === "us") return 1; if (w === "them") return 0;
  const pServe = lp?.pServe ?? 0.45, pReceive = lp?.pReceive ?? 0.55;
  let wins = 0; const N = 300, maxRallies = target * 4 + 30;
  for (let i = 0; i < N; i++) {
    let a = us, b = them, srv = serving, mShift = 0.04 * m;
    for (let g = 0; g < maxRallies; g++) {
      if (a >= target && a - b >= WIN_BY) { wins++; break; }
      if (b >= target && b - a >= WIN_BY) break;
      const p = Math.min(0.85, Math.max(0.15, (srv === "us" ? pServe : pReceive) + mShift));
      if (Math.random() < p) { a++; srv = "us"; } else { b++; srv = "them"; }
      mShift *= 0.9; // 平均回帰
    }
  }
  return wins / N;
}

// ====== 第1段階: ローカル警戒度 ======
function assessThreat(log, us, them, labelOf, toFactor = 0.45, target = SET_TARGET) {
  const series = momentumSeries(log, toFactor);
  const m = series[series.length - 1];
  const factors = [];
  let score = 0;

  const lastTO = log.map(r => r.type).lastIndexOf("timeout");
  const since = (lastTO === -1 ? log : log.slice(lastTO + 1)).filter(r => r.type === "rally");
  let streak = 0;
  for (let i = since.length - 1; i >= 0; i--) { if (since[i].e === -1) streak++; else break; }
  if (streak >= 2) {
    const v = streak === 2 ? 1.2 : 2.4 + (streak - 3) * 1.0;
    score += v; factors.push({ label: `${streak}連続失点`, v });
  }
  const tail = since.slice(-3);
  if (tail.length === 3 && tail.every(r => r.e === -1 && tKey(r.target) === tKey(tail[0].target))) {
    score += 1.0; factors.push({ label: tail[0].target.team === "us" ? "同じ選手のミスが続いている" : tail[0].target.unknown || !(tail[0].target.idx >= 0) ? "同じ形の失点が続いている" : `${labelOf(tail[0].target)}に続けて取られている`, v: 1.0 });
  }
  const k = Math.min(4, series.length - 1);
  const dM = m - series[series.length - 1 - k];
  if (dM < -0.8) {
    const v = Math.min(2.0, -dM * 0.7);
    score += v; factors.push({ label: "流れが急に悪くなった", v });
  }
  if (m < -1.5) {
    const v = Math.min(1.5, (-m - 1.5) * 0.6);
    score += v; factors.push({ label: "流れが相手側にある", v });
  }
  const lead = us - them;
  if (lead > 0) {
    const v = -Math.min(2.5, lead * 0.35);
    score += v; factors.push({ label: `${lead}点リード中(余裕あり)`, v });
  } else if (lead < -3) {
    const v = Math.min(1.2, -lead * 0.15);
    score += v; factors.push({ label: `${-lead}点ビハインド`, v });
  }
  const endgame = Math.max(us, them) >= target - 5;
  if (endgame && Math.abs(lead) <= 3) {
    const v = score > 0 ? score * 0.35 : 0.8;
    score += v; factors.push({ label: "セット終盤の競り合い", v });
  }
  if (us >= target - 1 && them >= target - 1) {
    score += 1.2; factors.push({ label: "デュース突入(1本の重みが最大)", v: 1.2 });
  } else if (them >= target - 4 && lead < 0) {
    score += 1.0; factors.push({ label: "相手がセットポイント圏に接近", v: 1.0 });
  }
  return { score: Math.max(0, score), factors, streak, m, dM, lead };
}

// ====== Claude API共通呼び出し ======
// APIキー(AI学習センターで設定、localStorage保存)がある場合のみ実際にLLMを呼ぶ。
// 未設定・失敗時はnullを返し、各機能はルールベース生成にフォールバックする。
const API_KEY_KEY = "vbmc_api_key";
async function callClaude(prompt, apiKey) {
  if (!apiKey) return null;
  try {
    const res = await fetch("https://api.anthropic.com/v1/messages", {
      method: "POST",
      headers: {
        "Content-Type": "application/json",
        "x-api-key": apiKey,
        "anthropic-version": "2023-06-01",
        "anthropic-dangerous-direct-browser-access": "true",
      },
      body: JSON.stringify({ model: "claude-sonnet-4-6", max_tokens: 1000, messages: [{ role: "user", content: prompt }] }),
    });
    const data = await res.json();
    const text = (data.content?.map(c => c.text || "").join("") || "").replace(/```json|```/g, "").trim();
    return JSON.parse(text);
  } catch { return null; }
}

// ====== ★ベンチに見せる「記録された事実」 ======
// APIキーが無いときは戦術の指示文を作らない(コースや守備位置は記録しておらず、定型文では的外れになるため)。
// 代わりに、実際に記録した得点・失点から分かることだけを並べ、対策は人が決める。
const LOSS_WORDS = { "被スパイク": "相手のスパイク", "被サーブ": "相手のサービスエース", "被ブロック": "相手のブロック", "自滅エラー": "自分たちのミス" };
// 記録者が選手を選んだプレーだけを本数順に集計(不明な選手・自動で割り当てたサーバーは数えない)
function topPlayers(rs, plays) {
  const by = {};
  rs.forEach(r => {
    const t = r.target;
    if (!plays.includes(r.play) || !t || t.unknown || t.idx == null || t.idx < 0) return;
    const k = `${tKey(t)}-${t.libName || ""}`;
    (by[k] = by[k] || { t, n: 0 }).n++;
  });
  return Object.values(by).filter(x => x.n >= 2).sort((a, b) => b.n - a.n);
}
function buildBenchFacts(rallies, labelOf, { us, them, target }) {
  const facts = [];
  const last8 = rallies.slice(-8);
  let streak = 0;
  for (let i = rallies.length - 1; i >= 0 && rallies[i].e === -1; i--) streak++;
  if (them >= target - 1 && them > us) facts.push(`相手のセットポイント(${us}-${them})`);
  // 連続失点中ならその連続分、そうでなければ直近8ラリーの失点を内訳の対象にする
  const losses = streak >= 2 ? rallies.slice(-streak) : last8.filter(r => r.e === -1);
  if (streak >= 2) facts.push(`${streak}連続失点中(${us}-${them})`);
  else if (last8.length) facts.push(`直近${last8.length}ラリー: ${last8.length - losses.length}得点・${losses.length}失点`);
  if (losses.length) {
    const by = {};
    losses.forEach(r => { by[r.play] = (by[r.play] || 0) + 1; });
    facts.push("失点の内訳: " + Object.entries(by).sort((a, b) => b[1] - a[1]).map(([p, n]) => `${LOSS_WORDS[p] || p} ${n}本`).join("、"));
  }
  const hurt = topPlayers(last8.filter(r => r.e === -1), ["被スパイク", "被ブロック"])[0];
  if (hurt) facts.push(`${labelOf(hurt.t)}に直近${last8.length}ラリーで${hurt.n}本取られている`);
  const hot = topPlayers(rallies.filter(r => r.e === 1), ["スパイク"]);
  if (hot.length) facts.push("このセットよく決めている選手: " + hot.filter(x => x.n === hot[0].n).slice(0, 2).map(x => `${labelOf(x.t)}(${x.n}本)`).join("、"));
  return facts.length ? facts : ["まだ記録が少ないため、表示できる情報がありません"];
}

// ====== 第2段階: LLM最終判定 ======
async function judgeWithLLM(ctx) {
  const ralliesTxt = ctx.recent.map(r => `${r.e === 1 ? "得点" : "失点"}(${r.play}/${ctx.labelOf(r.target)})`).join("→");
  const prompt = `あなたはバレーボールの試合分析AI。今タイムアウトを取るべきか判定せよ。
判断基準: 先行研究では2〜3連続失点時のタイムアウトが有効。ただし大量リード中は温存が合理的、セット終盤(残り5点以内)やデュースの接戦は早めの介入が有効、TOは1セット${MAX_TIMEOUTS}回のみ、ラッキーな失点と構造的に攻略されている失点(同じ選手から等)を区別すること。セットは${ctx.target}点先取・2点差制。
状況: スコア自${ctx.us}-${ctx.them}相手 / 残TO${ctx.timeoutsLeft} / M=${ctx.m.toFixed(2)}(±5,負=劣勢) / ΔM=${ctx.dM.toFixed(2)} / 連続失点${ctx.streak}本 / セット獲得確率${Math.round(ctx.wp * 100)}% / サーブ権:${ctx.serving === "us" ? "自チーム" : "相手"}
直近: ${ralliesTxt}
${ctx.learnNote ? `学習知見(プロ・過去試合の蓄積データ統計。判定の参考にせよ): ${ctx.learnNote}\n` : ""}警戒度: ${ctx.score.toFixed(1)} (${ctx.factors.map(f => f.label).join("、")})
adviceでは選手名・ポジションを使って具体的に指示すること。
次のJSONのみ出力(前置き・フェンス禁止):
{"alert": true/false, "urgency": 1-5, "reason": "40字以内", "advice": "指示2文90字以内(falseでも声かけ案)"}`;
  const parsed = await callClaude(prompt, ctx.apiKey);
  return parsed && typeof parsed.alert === "boolean" ? parsed : null;
}

// ルールベース判定: アラート可否は警戒度。理由には、実際に警戒度を上げた(下げた)要因をそのまま出す
function localVerdict(threat, facts) {
  const alert = threat.score >= LOCAL_ALERT_THRESHOLD;
  const up = threat.factors.filter(f => f.v > 0).sort((a, b) => b.v - a.v).map(f => f.label);
  const down = threat.factors.filter(f => f.v < 0).map(f => f.label);
  const reason = alert ? up.slice(0, 3).join("、") : (down[0] || "まだ提案の基準に届いていない");
  return { alert, urgency: alert ? 4 : 2, reason, facts, offline: true };
}

function next3Outcome(log, fromIndex) {
  const after = log.slice(fromIndex).filter(r => r.type === "rally").slice(0, 3);
  if (!after.length) return null;
  return { won: after.filter(r => r.e === 1).length, n: after.length };
}

// ====== ★研究用: TOごとの状況タグ+直後結果を分析用CSVに書き出す ======
// 保存済みログから「TO 1件=1行」を復元し、状況(点差・連続失点・M値・サーブ権・警戒度・推奨有無)と
// 直後の結果(次3本得点数・ラン停止・モメンタム回復)をタグ付け。平均回帰対策に「TOを取らなかった
// 同等状況(連続失点2〜3本)」の対照行も出力する。TO効果の検証(推奨TO vs 勘/無視 vs 対照)に使う。
function buildAnalysisCsv(entries) {
  const dummy = () => "";
  const rows = [];
  const mAfterN = (log, series, fromIndex, n) => {
    let c = 0, idx = fromIndex;
    for (let j = fromIndex; j < log.length; j++) { if (log[j].type === "rally") { c++; idx = j + 1; if (c >= n) break; } }
    return series[Math.min(idx, series.length - 1)] ?? 0;
  };
  const runStop = (log, fromIndex) => {
    const nxt = log.slice(fromIndex).filter(r => r.type === "rally").slice(0, 2);
    return nxt.length && nxt.some(r => r.e === 1) ? 1 : 0;
  };
  (entries || []).forEach(e => {
    (e.sets || []).forEach(s => {
      const log = s.log || [];
      if (!log.length) return;
      const series = momentumSeries(log, 0.45);
      // 各イベント直前の score / streak を前計算
      const bU = [], bT = [], bS = [];
      let us = 0, them = 0, streak = 0;
      for (let i = 0; i < log.length; i++) {
        bU[i] = us; bT[i] = them; bS[i] = streak;
        const r = log[i];
        if (r.type === "rally") { if (r.e === 1) { us++; streak = 0; } else { them++; streak++; } }
      }
      bU[log.length] = us; bT[log.length] = them; bS[log.length] = streak;
      // 各indexのサーブ権(近傍ラリーのservingAtStart)
      const serv = new Array(log.length + 1).fill("us"); let ls = "us";
      for (let i = log.length - 1; i >= 0; i--) { if (log[i].type === "rally" && log[i].servingAtStart) ls = log[i].servingAtStart; serv[i] = ls; }
      serv[log.length] = ls;

      const emit = (p, ev, outFrom) => {
        const m = series[p] ?? 0;
        const dM = m - (series[Math.max(0, p - 4)] ?? 0);
        const th = assessThreat(log.slice(0, p), bU[p], bT[p], dummy, 0.45, 25);
        let lastLoss = "";
        for (let j = p - 1; j >= 0; j--) { if (log[j].type === "rally") { if (log[j].e === -1) lastLoss = log[j].play; break; } }
        const o = next3Outcome(log, outFrom) || { won: 0, n: 0 };
        const rec = mAfterN(log, series, outFrom, 3) > m ? 1 : 0;
        rows.push({
          match: e.label || "", source: e.source || "", set: s.setNo || "",
          event: ev, us: bU[p], them: bT[p], margin: bU[p] - bT[p], streak: bS[p],
          m: m.toFixed(2), dM: dM.toFixed(2), serving: serv[p] === "us" ? "自" : "相手",
          threat: th.score.toFixed(1), recommended: th.score >= LOCAL_ALERT_THRESHOLD ? 1 : 0,
          w3: o.won, n3: o.n, runStop: runStop(log, outFrom), momRec: rec,
        });
      };
      for (let i = 0; i < log.length; i++) {
        const r = log[i];
        if (r.type === "timeout") {
          emit(i, (r.team ?? "us") === "us" ? "自TO" : "相手TO", i + 1);
        } else if (r.type === "rally") {
          // 対照(TOなし): このラリー後の連続失点が2〜3本で、直後がTOでない場面
          const after = bS[i + 1];
          if ((after === 2 || after === 3) && !(log[i + 1] && log[i + 1].type === "timeout")) {
            const o = next3Outcome(log, i + 1);
            if (o && o.n > 0) emit(i + 1, "対照", i + 1);
          }
        }
      }
    });
  });
  const cols = [["match", "試合名"], ["source", "種別"], ["set", "セット"], ["event", "イベント"],
    ["us", "自得点"], ["them", "相手得点"], ["margin", "点差"], ["streak", "連続失点"],
    ["m", "モメンタムM"], ["dM", "ΔM"], ["serving", "サーブ"], ["threat", "警戒度"],
    ["recommended", "推奨"], ["w3", "直後3本得点"], ["n3", "直後3本総数"], ["runStop", "ラン停止"], ["momRec", "M回復"]];
  const esc = v => { const s = String(v ?? ""); return /[",\n]/.test(s) ? `"${s.replace(/"/g, '""')}"` : s; };
  const head = cols.map(c => c[1]).join(",");
  const body = rows.map(r => cols.map(c => esc(r[c[0]])).join(",")).join("\n");
  return "﻿" + head + "\n" + body; // BOM付き(Excelの日本語文字化け防止)
}

// ====== ★研究用(Q1): 流れ指標の予測力を検証する分析CSV ======
// 各ラリー直前の状態を1行=1標本として出力する。「その時点までの情報だけで作った流れM」と、
// 「まだ起きていない直後の結果(次1本・次3本)」を並べ、Mが次の展開を予測できるか(Q1)を検証する。
// ベースライン(単純な直近3本の得点率)も併記し、"重み付け+減衰"がそれを上回るかを比較できる。
function buildMomentumCsv(entries) {
  const rows = [];
  (entries || []).forEach(e => {
    (e.sets || []).forEach(s => {
      const log = s.log || [];
      if (!log.length) return;
      const series = momentumSeries(log, 0.45); // series[i] = log[0..i-1]まで処理後のM(=iより前の情報のみ)
      // 各indexのサーブ権(近傍ラリーのservingAtStartを後方から伝播)
      const serv = new Array(log.length + 1).fill("us"); let ls = "us";
      for (let i = log.length - 1; i >= 0; i--) { if (log[i].type === "rally" && log[i].servingAtStart) ls = log[i].servingAtStart; serv[i] = ls; }
      let us = 0, them = 0, streak = 0;
      const hist = []; // これまでのラリー結果(+1/-1)
      let rallyNo = 0;
      for (let i = 0; i < log.length; i++) {
        const r = log[i];
        if (r.type !== "rally") continue;
        rallyNo++;
        const m = series[i] ?? 0;                       // このラリー直前のM(過去情報のみ)
        const dM = m - (series[Math.max(0, i - 4)] ?? 0); // 直近4本のMの傾き(勢いの向き)
        const prev3 = hist.slice(-3);                   // ベースライン用: 直近3本の結果
        const prevRate = prev3.length ? prev3.filter(x => x === 1).length / prev3.length : "";
        const nextPoint = r.e === 1 ? 1 : 0;            // 予測対象①: 次の1本を取れたか
        const o = next3Outcome(log, i) || { won: 0, n: 0 }; // 予測対象②: このラリー含む直後3本
        const net3 = o.n ? o.won - (o.n - o.won) : "";  // 直後3本の得失点収支
        rows.push({
          match: e.label || "", source: e.source || "", set: s.setNo || "", rally: rallyNo,
          us, them, margin: us - them, streak,
          serving: serv[i] === "us" ? "自" : "相手",
          m: m.toFixed(3), dM: dM.toFixed(3),
          prevRate: prevRate === "" ? "" : prevRate.toFixed(2),
          nextPoint, w3: o.won, n3: o.n, net3,
        });
        // 状態を次ラリーへ更新
        hist.push(r.e === 1 ? 1 : -1);
        if (r.e === 1) { us++; streak = 0; } else { them++; streak++; }
      }
    });
  });
  const cols = [["match", "試合名"], ["source", "種別"], ["set", "セット"], ["rally", "ラリー番号"],
    ["us", "自得点"], ["them", "相手得点"], ["margin", "点差"], ["streak", "連続失点"],
    ["serving", "サーブ"], ["m", "流れM(直前)"], ["dM", "ΔM(直近4本)"],
    ["prevRate", "直近3本得点率(基準)"], ["nextPoint", "次1本取得"],
    ["w3", "直後3本得点"], ["n3", "直後3本総数"], ["net3", "直後3本収支"]];
  const esc = v => { const s = String(v ?? ""); return /[",\n]/.test(s) ? `"${s.replace(/"/g, '""')}"` : s; };
  const head = cols.map(c => c[1]).join(",");
  const body = rows.map(r => cols.map(c => esc(r[c[0]])).join(",")).join("\n");
  return "﻿" + head + "\n" + body; // BOM付き(Excelの日本語文字化け防止)
}

function calibrateWeights(logs) {
  let losses = [], inRush = [];
  for (const log of logs) {
    const rallies = log.filter(r => r.type === "rally");
    losses.push(...rallies.filter(r => r.e === -1));
    let run = [];
    for (const r of rallies) {
      if (r.e === -1) run.push(r);
      else { if (run.length >= 3) inRush.push(...run); run = []; }
    }
    if (run.length >= 3) inRush.push(...run);
  }
  if (losses.length < 5 || inRush.length < 3) return [];
  const out = [];
  for (const p of PLAYS.lose) {
    const overall = losses.filter(r => r.play === p.label).length / losses.length;
    const rush = inRush.filter(r => r.play === p.label).length / inRush.length;
    if (overall > 0 && rush / overall >= 1.25 && rush > 0.2) {
      out.push({
        play: p.label, current: p.w, suggested: Math.round((p.w + 0.3) * 10) / 10,
        note: `ラッシュ中の出現率${Math.round(rush * 100)}%(通常${Math.round(overall * 100)}%)`,
      });
    }
  }
  return out;
}

// ====== ★モメンタム予報エンジン(崩れパターンの自動発見 + 事前予知) ======
// 本作の核「事後分析でも事中警告でもなく"予知"へ」。蓄積ログから連鎖失点(崩れ)の
// 引き金になるプレー系列をマイニングし、試合中はその「崩れの型」との一致度から
// 数本先の崩壊リスクを天気予報のように提示する。データが無くてもバレーの定石トリガーで動く。
function mineMomentumPatterns(logs) {
  const collapses = [], comebacks = [];
  const triggerFirst = {}, comebackFirst = {};
  const seen = {}; // seen[L]=損失ストリークが長さLに到達した回数 → 条件付き継続確率に使う
  for (const log of logs) {
    const rs = (log || []).filter(r => r.type === "rally");
    // 連続失点(≥3)=崩れ / 連続得点(≥3)=反撃 の run を抽出し、最初のプレーを引き金として集計
    let i = 0;
    while (i < rs.length) {
      const e = rs[i].e; let j = i;
      while (j < rs.length && rs[j].e === e) j++;
      const len = j - i;
      if (e === -1 && len >= 3) { collapses.push(len); triggerFirst[rs[i].play] = (triggerFirst[rs[i].play] || 0) + 1; }
      if (e === 1 && len >= 3) { comebacks.push(len); comebackFirst[rs[i].play] = (comebackFirst[rs[i].play] || 0) + 1; }
      i = j;
    }
    // 損失ストリークの条件付き継続確率: P(L+1に伸びる | Lに到達)= seen[L+1]/seen[L]
    let s = 0;
    for (const r of rs) { if (r.e === -1) { s++; seen[s] = (seen[s] || 0) + 1; } else s = 0; }
  }
  const rank = (obj, denom) => Object.entries(obj).sort((a, b) => b[1] - a[1])
    .slice(0, 3).map(([play, count]) => ({ play, count, pct: denom ? count / denom : 0 }));
  const pExtend = {};
  for (let L = 1; L <= 4; L++) if (seen[L]) pExtend[L] = (seen[L + 1] || 0) / seen[L];
  return {
    collapseCount: collapses.length, comebackCount: comebacks.length,
    topTriggers: rank(triggerFirst, collapses.length), topComeback: rank(comebackFirst, comebacks.length),
    pExtend, seen,
    ready: collapses.length >= 2, // パターンが意味を持つ最低データ量
  };
}

// 試合中の崩壊リスク予報: 直近の失点系列が「崩れの型」とどれだけ一致するか(0-100%)
function forecastCollapse(recent, patterns, opts = {}) {
  const losses = [];
  for (let i = recent.length - 1; i >= 0; i--) { if (recent[i].e === -1) losses.unshift(recent[i]); else break; }
  const trailing = losses.length;
  let risk = [0, 18, 44, 66, 82][Math.min(4, trailing)];
  let trigger = null, learnedHit = false;
  // 学習: 現在のストリーク長から「もう1本失点して崩れが伸びる」経験的確率を混ぜる
  const pExt = patterns?.pExtend?.[trailing];
  if (typeof pExt === "number" && (patterns.seen?.[trailing] || 0) >= 3) { risk = Math.round(risk * 0.45 + pExt * 100 * 0.55); learnedHit = true; }
  // 定石トリガー(バレーの崩れの典型)
  const last2 = losses.slice(-2).map(r => r.play);
  if (last2.length === 2 && last2.every(p => p === "被サーブ")) { risk += 15; trigger = "相手のサービスエースが2本続いている"; }
  else if (losses.filter(r => r.play === "自滅エラー").length >= 2) { risk += 12; trigger = "この連続失点の中に、自分たちのミスが2本以上ある"; }
  else if (last2.length === 2 && last2.every(p => p === "被スパイク")) { risk += 9; trigger = "相手のスパイクで2本続けて失点している"; }
  if (opts.justLostServe && trailing >= 1) risk += 7;
  if (opts.dM < -0.4) risk += Math.min(12, -opts.dM * 9);
  // 学習した引き金(過去の崩れがどのプレーから始まったか)で文面を補強
  if (!trigger && trailing >= 1 && patterns?.ready && patterns.topTriggers[0]?.pct >= 0.4) {
    const t = patterns.topTriggers[0];
    trigger = `過去の連続失点の${Math.round(t.pct * 100)}%が「${t.play}」から始まっている`; learnedHit = true;
  }
  risk = Math.max(0, Math.min(99, Math.round(risk)));
  const level = risk < 20 ? { i: "☀️", t: "低い", c: "#46d68c" }
    : risk < 40 ? { i: "🌤", t: "やや低い", c: "#46d68c" }
      : risk < 60 ? { i: "☁️", t: "やや高い", c: "#FFC83D" }
        : risk < 78 ? { i: "🌧", t: "高い", c: "#FF8C42" }
          : { i: "⛈", t: "とても高い", c: "#FF4A3D" };
  return { risk, trailing, trigger, level, learnedHit };
}

// 着地点予測: 次Nラリーの点差をモンテカルロで前向きに回し、確率帯(P10/P50/P90)を返す
function forecastCone(us, them, m, serving, lp, N = 6) {
  const pServe = lp?.pServe ?? 0.45, pReceive = lp?.pReceive ?? 0.55, sims = 240;
  const cols = Array.from({ length: N + 1 }, () => []);
  for (let s = 0; s < sims; s++) {
    let a = us, b = them, srv = serving, mShift = 0.04 * m;
    cols[0].push(a - b);
    for (let g = 1; g <= N; g++) {
      const p = Math.min(0.85, Math.max(0.15, (srv === "us" ? pServe : pReceive) + mShift));
      if (Math.random() < p) { a++; srv = "us"; } else { b++; srv = "them"; }
      mShift *= 0.9; cols[g].push(a - b);
    }
  }
  const q = (arr, t) => { const z = [...arr].sort((x, y) => x - y); return z[Math.floor(t * (z.length - 1))]; };
  return cols.map(col => ({ p10: q(col, 0.1), p50: q(col, 0.5), p90: q(col, 0.9) }));
}

async function practiceMenu(stats, apiKey) {
  const prompt = `バレーボール初中級チームのコーチAI。今日の試合の弱点データから次回練習メニューを提案せよ。
弱点: ${stats}
次のJSON配列のみ出力(フェンス禁止): [{"title":"メニュー名","desc":"やり方40字以内","mins":分数}] 3件`;
  const parsed = await callClaude(prompt, apiKey);
  return Array.isArray(parsed) ? parsed.slice(0, 3) : null;
}
const FALLBACK_MENU = [
  { title: "3本確実リターン", desc: "乱打で「3本で返す」だけを20本連続成功するまで", mins: 20 },
  { title: "サーブカット集中", desc: "サーバー2人で交互に打ち、レシーブ位置を毎回声出し", mins: 15 },
  { title: "連続失点シミュレーション", desc: "0-3ビハインド想定からのゲーム形式で立て直し練習", mins: 25 },
];

// ====== ★AI実況: 試合ストーリー生成 ======
async function matchStory(summary, apiKey) {
  const prompt = `あなたは熱血スポーツ実況アナウンサー。アマチュアバレーの試合データから、チームが盛り上がる短い実況風ハイライト記事を書け。
データ: ${summary}
選手名を使い、ターニングポイントを劇的に描写すること。
次のJSONのみ出力(フェンス禁止): {"headline":"見出し15字以内","story":"本文200字以内"}`;
  const parsed = await callClaude(prompt, apiKey);
  return parsed?.story ? parsed : null;
}

// ====== ★AI学習エンジン: プロ・春高・自チームの試合記録から学習 ======
// 観戦学習モードで記録した試合やインポートしたJSONを蓄積し、
// サイドアウト率・W_t重み・TO効果・サーブ順別強さを統計学習してAI各所に適用する。
const LEARN_KEY = "vbmc_learn_v1";
function loadLearnEntries() {
  try { return JSON.parse(localStorage.getItem(LEARN_KEY)) || []; } catch { return []; }
}
function saveLearnEntries(entries) {
  try { localStorage.setItem(LEARN_KEY, JSON.stringify(entries)); } catch { /* 容量超過等は無視 */ }
}
// ★試合の「中身の指紋」: 最初のラリーの記録時刻+総ラリー数。端末をまたいでも同じ試合なら一致する(重複判定用)
function entrySig(e) {
  const rs = (e?.sets || []).flatMap(s => (s.log || []).filter(r => r.type === "rally"));
  return rs.length && rs[0].t ? `${rs[0].t}-${rs.length}` : null;
}

function computeLearnedParams(entries) {
  if (!entries.length) return null;
  const logs = entries.flatMap(e => (e.sets || []).map(s => s.log || []));
  const rallies = logs.flat().filter(r => r && r.type === "rally");
  if (rallies.length < 10) return null;

  // サーブ側/レシーブ側の得点率(サイドアウト率)
  const known = rallies.filter(r => r.servingAtStart === "us" || r.servingAtStart === "them");
  let pServe = null, pReceive = null;
  if (known.length >= 30) {
    const recvWin = known.filter(r => (r.servingAtStart === "us" ? r.e === -1 : r.e === 1)).length;
    pReceive = Math.min(0.75, Math.max(0.4, recvWin / known.length));
    pServe = 1 - pReceive;
  }

  // タイムアウト効果(チーム別) → 自チームTOの立て直し率からモメンタム分断係数を学習
  // ※過去データでteam未記録のTOは自チーム扱い(旧バージョンは自チームTOのみ記録していたため)
  const eventOuts = (type, team) => logs.flatMap(log =>
    log.map((r, i) => r.type === type && (team === null || (r.team ?? "us") === team) ? i : -1)
      .filter(i => i >= 0).map(i => next3Outcome(log, i + 1))
  ).filter(Boolean);
  const rate3 = arr => arr.length >= 3 ? arr.reduce((s, o) => s + o.won, 0) / arr.reduce((s, o) => s + o.n, 0) : null;
  const toRate = rate3(eventOuts("timeout", "us"));
  const toRateOpp = rate3(eventOuts("timeout", "them")); // 相手TO後にこちらが得点を維持できているか
  const subRate = rate3(eventOuts("sub", "us"));         // 自チームの交代直後3本の得点率
  const toFactor = toRate === null ? 0.45 : Math.min(0.6, Math.max(0.25, 0.6 - 0.3 * toRate));

  // W_t 重みの自動補正(失点ラッシュに偏るプレーを重く)
  const calib = calibrateWeights(logs);
  const weights = {};
  calib.forEach(c => { weights[c.play] = c.suggested; });

  // サーブ順(P1に立つ選手)別の得失点 ※自チームの試合のみ
  const byServer = Array.from({ length: 6 }, () => ({ won: 0, lost: 0 }));
  let byServerN = 0;
  entries.filter(e => e.source === "own" && e.lineup?.us).forEach(e => {
    (e.sets || []).forEach(s => (s.log || []).forEach(r => {
      if (r.type === "rally" && typeof r.rotUs === "number") {
        const idx = e.lineup.us[r.rotUs];
        if (byServer[idx]) { byServer[idx][r.e === 1 ? "won" : "lost"]++; byServerN++; }
      }
    }));
  });

  // 失点プレー内訳(レポート用)
  const lossPlays = {};
  rallies.filter(r => r.e === -1).forEach(r => { lossPlays[r.play] = (lossPlays[r.play] || 0) + 1; });

  const note = [
    `${entries.length}試合${rallies.length}ラリーから学習`,
    pServe !== null ? `サーブ時得点率${Math.round(pServe * 100)}%/レシーブ時${Math.round(pReceive * 100)}%` : null,
    toRate !== null ? `自TO後3本の立て直し率${Math.round(toRate * 100)}%` : null,
    toRateOpp !== null ? `相手TO後の得点維持率${Math.round(toRateOpp * 100)}%` : null,
    subRate !== null ? `交代直後3本の得点率${Math.round(subRate * 100)}%` : null,
    calib.length ? `連続失点の引き金: ${calib.map(c => c.play).join("・")}` : null,
  ].filter(Boolean).join(" / ");

  return { matches: entries.length, ralliesN: rallies.length, pServe, pReceive, toRate, toRateOpp, subRate, toFactor, weights, calib, byServer, byServerN, lossPlays, note };
}

// ★AIローテ最適化: 学習したサーブ順別得失点差から、最初のサーバーを誰にすべきか探索
// (序盤ほど出現回数が多いので減衰重み付き。対角関係は保ったまま開始位置だけ回す)
function bestServeOrder(lineupUs, byServer) {
  const sc = o => {
    let s = 0;
    for (let k = 0; k < 6; k++) {
      const st = byServer[lineupUs[(o + k) % 6]];
      s += (st ? st.won - st.lost : 0) * Math.pow(0.85, k);
    }
    return s;
  };
  let best = 0;
  for (let o = 1; o < 6; o++) if (sc(o) > sc(best)) best = o;
  return { offset: best, score: sc(best), current: sc(0) };
}

// ★AI戦術レポート: 蓄積学習データの統計から次戦に向けた戦術知見を生成
async function scoutReport(summary, apiKey) {
  const prompt = `あなたはバレーボールのデータアナリスト。チームが蓄積した試合学習データ(プロ・春高の観戦記録や自チームの試合)の統計サマリーから、次の試合に向けた戦術レポートを作成せよ。
データ: ${summary}
具体的で実行可能な助言にすること。精神論は禁止。
次のJSONのみ出力(フェンス禁止): {"title":"レポート題15字以内","points":["戦術ポイント60字以内","…"]} pointsは4件`;
  const parsed = await callClaude(prompt, apiKey);
  return parsed && Array.isArray(parsed.points) ? parsed : null;
}

// ====== ★AIフォームラボ: ブラウザ内リアルタイム骨格解析(MediaPipe Pose) ======
// カメラまたは動画ファイルから33点の骨格をリアルタイム推定し、オーバーハンドスイング
// (スパイク/サーブ)を自動検出して採点する。映像は端末内で処理され、外部送信されない。
const MP_URL = "https://cdn.jsdelivr.net/npm/@mediapipe/tasks-vision@0.10.14";
// 検出精度モデル(lite=軽量/full=標準/heavy=高精度)。スマホはfull推奨、heavyはPC向き
const POSE_MODELS = {
  lite: "https://storage.googleapis.com/mediapipe-models/pose_landmarker/pose_landmarker_lite/float16/1/pose_landmarker_lite.task",
  full: "https://storage.googleapis.com/mediapipe-models/pose_landmarker/pose_landmarker_full/float16/1/pose_landmarker_full.task",
  heavy: "https://storage.googleapis.com/mediapipe-models/pose_landmarker/pose_landmarker_heavy/float16/1/pose_landmarker_heavy.task",
};
// 計測に必須のランドマーク(鼻・手首・膝・足首)。これらの可視性が低いフレームは計測除外
const KEY_VIS_POINTS = [0, 15, 16, 25, 26, 27, 28];
// 骨格EMA平滑化: 体幹・脚は滑らか重視、腕・手首は追従重視(一律に強くかけるとスイング速度・打点が潰れる)
// ★One Euro Filter(実時間ポーズ推定の業界標準ノイズ除去)。
// 低速時は強く平滑化してジッタを除去し、高速時は平滑化を弱めて遅れ(打点・スイングの潰れ)を防ぐ
// =速度適応。固定EMA(ジッタを拾うか動きを潰すかの二択)より角度・高さの計測が安定する。
const OE_MINCUT = 4.0, OE_BETA = 1.5, OE_DCUT = 1.0;
const oeAlpha = (dt, cutoff) => { const tau = 1 / (2 * Math.PI * cutoff); return 1 / (1 + tau / dt); };
// 1座標ぶんのOne Euro更新。前回の平滑値prevVと平滑微分prevDから新しい{v,d}を返す
function oeStep(prevV, prevD, raw, dt) {
  const dRaw = (raw - prevV) / dt;
  const aD = oeAlpha(dt, OE_DCUT);
  const d = aD * dRaw + (1 - aD) * prevD;
  const aX = oeAlpha(dt, OE_MINCUT + OE_BETA * Math.abs(d));
  return { v: aX * raw + (1 - aX) * prevV, d };
}
// 1回のスパイク中、助走バックスイングと打撃が別々に検出されるのを防ぐ統合窓(ms)。
// この時間内に起きた複数の検出はまとめ、最も高く手が到達した1本(=ボールを打つ瞬間)だけ採用する。
const SWING_MERGE_MS = 900;
const FORM_REF_KEY = "vbmc_form_ref_v1";
const POSE_LINKS = [[11, 12], [11, 13], [13, 15], [12, 14], [14, 16], [11, 23], [12, 24], [23, 24], [23, 25], [25, 27], [24, 26], [26, 28]];

// 3点のなす角(z座標があれば3Dで計算、なければ2D)
const angleDeg = (a, b, c) => {
  const v1 = { x: a.x - b.x, y: a.y - b.y, z: (a.z ?? 0) - (b.z ?? 0) };
  const v2 = { x: c.x - b.x, y: c.y - b.y, z: (c.z ?? 0) - (b.z ?? 0) };
  const m = Math.hypot(v1.x, v1.y, v1.z) * Math.hypot(v2.x, v2.y, v2.z) || 1e-9;
  return Math.acos(Math.min(1, Math.max(-1, (v1.x * v2.x + v1.y * v2.y + v1.z * v2.z) / m))) * 180 / Math.PI;
};
const dist3 = (a, b) => Math.hypot(a.x - b.x, a.y - b.y, (a.z ?? 0) - (b.z ?? 0));

// スイング1本の採点(満点100)。
// 旧配点は「腕をまっすぐ上げるだけ」で打点+肘の65点がほぼ自動で入り、速度を見ていなかったため
// 崩れたフォームでも90点台が出ていた。良いフォームを実際に分ける「振りの速さ」と
// 「テイクバック(振り始め前に肘を曲げて引けているか)」を採点の中心に置き、しきい値も厳格化。
// 採点の内訳(満点100の配点と、各項目で実際に獲得した点)。採点UIと同じ単一の真実源。
function repBreakdown(r) {
  const c01 = v => Math.min(1, Math.max(0, v));
  // 採点はインパクト姿勢の角度・高さ(信頼できる計測)のみで100点。配点合計=100。
  // 振り速度とジャンプは単眼スマホでは計測が不安定なため "参考値(info)" として表示のみ(採点外)。
  return [
    { key: "打点の高さ", earned: c01((r.maxWristH - 0.18) / 0.27) * 35, max: 35, val: `+${Math.round(r.maxWristH * 100)}`, unit: "%", goal: "+45%", lower: false },
    { key: "肘の伸び", earned: c01(((r.elbowAtMax ?? 120) - 120) / 55) * 25, max: 25, val: `${Math.round(r.elbowAtMax ?? 120)}`, unit: "°", goal: "175°", lower: false },
    { key: "テイクバック", earned: c01((135 - (r.minElbow ?? 150)) / 50) * 20, max: 20, val: `${Math.round(r.minElbow ?? 150)}`, unit: "°", goal: "85°以下", lower: true },
    { key: "沈み込み", earned: c01((140 - r.minKnee) / 45) * 20, max: 20, val: `${Math.round(r.minKnee)}`, unit: "°", goal: "95°以下", lower: true },
    { key: "振りの速さ", info: true, val: `${(r.maxSpeed ?? 0).toFixed(1)}`, unit: "", goal: "参考" },
    { key: "ジャンプ", info: true, missing: (r.maxJump ?? 0) < 0.03, val: `${Math.round((r.maxJump ?? 0) * 100)}`, unit: "%", goal: "参考" },
  ];
}
// 採点は info(参考値)を除いた項目で算出。合計max=100なので実質そのまま、念のため再正規化。
function repScore(r) {
  const items = repBreakdown(r).filter(b => !b.info && !b.missing);
  const maxSum = items.reduce((s, b) => s + b.max, 0) || 1;
  return Math.round(items.reduce((s, b) => s + b.earned, 0) / maxSum * 100);
}

function loadFormRef() {
  try { return JSON.parse(localStorage.getItem(FORM_REF_KEY)); } catch { return null; }
}

// ★お手本リスト(複数管理・ON/OFF・追加削除)
const FORM_REFS_KEY = "vbmc_form_refs_v1";
// プリセットは公開データ(石川祐希: 身長192cm・最高到達点351cm等)とエリート選手の
// 標準バイオメカニクス値からの推定。実映像を「動画ファイルを分析」→「お手本に登録」すれば実測値に置き換えられる。
const BUILTIN_REFS = [
  // ★実測: 石川祐希のスパイク映像(左斜め後ろ)を、タップ選択で本人に固定して3D骨格解析した計測値。
  //   (旧値はブロッカーへの乗り移りが疑われたため再計測済み)
  //   斜め後ろアングル+サンプリングの都合で打点・肘伸展は実際よりやや低めに出ている点に留意。
  //   引き肘82°・膝97°・跳躍59%(腰上昇約1m)は良好に取れている。
  { id: "preset-ishikawa-spike-real", label: "石川祐希 スパイク(実測)", kind: "スパイク", hit: 0.223, elbow: 112, knee: 97, jump: 0.595, n: 1, builtin: true, enabled: true },
  { id: "preset-ishikawa-spike", label: "石川祐希 スパイク", kind: "スパイク", hit: 0.44, elbow: 170, knee: 110, jump: 0.45, n: "推定", builtin: true, enabled: false },
  { id: "preset-ishikawa-jserve", label: "石川祐希 ジャンプサーブ", kind: "サーブ", hit: 0.46, elbow: 172, knee: 118, jump: 0.40, n: "推定", builtin: true, enabled: true },
];
function loadFormRefs() {
  try {
    const stored = JSON.parse(localStorage.getItem(FORM_REFS_KEY));
    if (Array.isArray(stored)) {
      // 組み込みプリセットの計測値をコードの最新値に同期(ON/OFF状態は端末側を維持)し、
      // アプリ更新で増えたプリセットはOFF状態で自動追加(比較対象は勝手に変えない)
      const synced = stored.map(r => {
        const b = BUILTIN_REFS.find(x => x.id === r.id);
        // プリセットの計測値は最新に同期しつつ、ユーザーが変更した名前・ON/OFFは保持する
        return b ? { ...b, enabled: r.enabled, label: r.label ?? b.label } : r;
      });
      const missing = BUILTIN_REFS.filter(b => !stored.some(r => r.id === b.id)).map(b => ({ ...b, enabled: false }));
      const merged = [...synced, ...missing];
      try { localStorage.setItem(FORM_REFS_KEY, JSON.stringify(merged)); } catch { /* noop */ }
      return merged;
    }
  } catch { /* 初回 */ }
  // 初回: プリセットを格納し、旧形式の単一お手本があれば移行
  const refs = BUILTIN_REFS.map(r => ({ ...r }));
  const old = loadFormRef();
  if (old && typeof old.hit === "number") {
    refs.forEach(r => { if (r.kind === (old.kind || "スパイク")) r.enabled = false; });
    refs.push({ id: `mig-${Date.now()}`, label: "マイお手本(移行)", kind: old.kind || "スパイク", hit: old.hit, elbow: old.elbow, knee: old.knee, jump: old.jump, n: old.n, enabled: true, savedAt: old.savedAt });
  }
  return refs;
}

// ★AIフォームコーチ: 骨格計測の統計からLLMが改善アドバイスを生成
async function formCoachLLM(summary, apiKey) {
  const prompt = `あなたはバレーボールのフォーム指導コーチAI。骨格推定AIで計測したオーバーハンドスイングの統計から、具体的な改善アドバイスを作成せよ。
計測値の意味: 打点=手首が鼻より上に出た高さ(身長比%、高いほど良い) / 肘角度=インパクト時の伸展(180°が完全伸展) / テイクバック肘=振り始め前にどこまで肘を曲げて引けたか(90°以下が理想、大きいと棒振り) / 振り速度=手首の最高速度(身長比/秒、6.0以上が理想) / 膝角度=助走時の最小値(小さいほど深く沈む) / ジャンプ=腰の上昇量(身長比%)
データ: ${summary}
体の使い方を具体的に指示すること。精神論は禁止。
次のJSONのみ出力(フェンス禁止): {"points":["アドバイス60字以内","…"]} 3件`;
  const parsed = await callClaude(prompt, apiKey);
  return parsed && Array.isArray(parsed.points) ? parsed.points : null;
}

// ★フォーム助言のルールベース生成: 採点と同じ基準で「弱い項目」を特定し、
// その時の実測値を入れて組み立てる(API未接続でも毎回その人のデータに合った内容になる)
function buildFormTips(avg) {
  const c01 = v => Math.min(1, Math.max(0, v));
  const items = [
    { s: c01((avg.speed - 1.5) / 4.5), tip: `振り速度が平均${avg.speed.toFixed(1)}身長/秒(目標6.0)。肩→肘→手首の順で鞭のように加速させ、最後に手首を走らせて振り切ろう。` },
    { s: c01((avg.hit - 0.15) / 0.23), tip: `打点が鼻上+${Math.round(avg.hit * 100)}%(目標+38%)。トスの最高点ではなく「自分の最高打点」で叩けるよう、ジャンプの頂点までスイングを我慢しよう。` },
    { s: c01((150 - avg.cock) / 60), tip: `テイクバックの肘が${Math.round(avg.cock)}°止まり(目標90°以下)。耳の横まで肘を引き、弓を引くように胸を張ってから振り出そう。` },
    { s: c01((avg.elbow - 120) / 50), tip: `インパクト時の肘が${Math.round(avg.elbow)}°(目標170°)。当たる瞬間に肘を伸ばし切り、ボールの上を叩いて最高点でミートしよう。` },
    { s: c01((150 - avg.knee) / 40), tip: `助走の沈み込みが膝${Math.round(avg.knee)}°(目標110°)。最後の2歩を「右・左ッ」と大きく踏み込み、深く沈んでから跳ぼう。` },
    { s: c01((avg.jump - 0.03) / 0.22), tip: `ジャンプが身長比+${Math.round(avg.jump * 100)}%。両腕を後ろから前上へ強く振り上げ、助走の勢いを縦に変換しよう。` },
  ];
  return items.sort((a, b) => a.s - b.s).slice(0, 3).map(i => i.tip);
}

// ====== ★音声コーチ(Web Speech API) ======
function speak(text) {
  try {
    speechSynthesis.cancel();
    const u = new SpeechSynthesisUtterance(text);
    u.lang = "ja-JP"; u.rate = 1.05;
    speechSynthesis.speak(u);
  } catch { /* 非対応環境は無視 */ }
}

// ====== ★演出エンジン: コーチの人格・ライブ実況・名場面検出 ======
// 「反応するだけのUI」から「一緒に戦うキャラクター」へ。すべてルールベース(API不要)で、
// 状態(モメンタム・崩壊リスク・局面)に応じて表情とセリフが変わる。セリフはラリー数で巡回し毎回変化。
const COACH_LINES = {
  storm: ["嵐が来てる…一回深呼吸だ!", "ここが踏ん張りどころ。全員で拾うぞ!", "落ち着け、1本ずつ取り返せばいい!"],
  danger: ["雲行きが怪しい…サーブカット集中!", "流れが向こうに行きかけてる。声を出せ!", "次の1本、丁寧にいこう。"],
  bad: ["まだ慌てる場面じゃない。基本に戻ろう。", "1本返せば流れは戻るぞ。", "繋ぎを大事に、リズムを作り直そう。"],
  flat: ["さあ、ここから流れを掴むぞ。", "最初のサーブカットが鍵だ。", "集中していこう。楽しむのを忘れるな。"],
  good: ["いい流れだ、このまま!", "相手が焦ってきたぞ。", "攻め続けろ、手を緩めるな!"],
  hot: ["最高の流れだ!畳みかけろ!", "完全にうちのペースだ!", "この勢い、誰にも止められないぞ!"],
  deuce: ["デュースだ。1本ずつ、確実に!", "ここからは心臓勝負。楽しんだ者勝ちだ!"],
  spUs: ["セットポイント!思い切っていけ!", "あと1本。いつも通りでいい!"],
  spThem: ["崖っぷちだが、1本返せば分からんぞ!", "開き直っていこう。失うものはない!"],
};
// ライブ実況(ルールベース)。{n}=選手名。得点/失点×プレー種別ごとにセリフを巡回
const TICKER_LINES = {
  win: {
    "スパイク": ["{n}のスパイクが炸裂!", "{n}、強打で仕留めた!", "{n}のアタックがコートに突き刺さる!"],
    "サービスエース": ["サービスエース!{n}、値千金の1本!", "{n}のサーブが走る!"],
    "ブロック": ["{n}の鉄壁ブロック!シャットアウト!", "止めた!{n}の壁がそびえ立つ!"],
    "相手エラー": ["相手のミスを誘った。いい圧力だ!", "相手エラー!流れはこっちだ!"],
  },
  lose: {
    "被スパイク": ["{n}に決められた…切り替えよう。", "{n}の強打、拾えず。"],
    "被サーブ": ["{n}のサーブに崩された。カット修正だ。", "サーブで崩される…並びを確認しよう。"],
    "被ブロック": ["{n}のブロックに捕まった。", "壁が高い…コースを散らそう。"],
    "自滅エラー": ["痛いミス…次で取り返そう。", "エラーが出た。落ち着いていこう。"],
  },
};
// 名場面の自動検出: セットごとのログから「連続得点」「連鎖を止めた」「逆転」「デュース制覇」を抽出
function detectHighlights(sets) {
  const out = [];
  (sets || []).forEach(s => {
    const rs = (s.log || []).filter(r => r.type === "rally");
    let us = 0, them = 0, winRun = 0, lossRun = 0, maxWinRun = 0, stopped = 0, maxDef = 0;
    rs.forEach(r => {
      if (r.e === 1) { us++; winRun++; maxWinRun = Math.max(maxWinRun, winRun); if (lossRun >= 4) stopped = Math.max(stopped, lossRun); lossRun = 0; }
      else { them++; lossRun++; winRun = 0; }
      maxDef = Math.max(maxDef, them - us);
    });
    const setNo = s.setNo || "?";
    if (maxWinRun >= 5) out.push({ e: "🔥", t: `${maxWinRun}連続得点`, d: `SET${setNo}` });
    if (stopped >= 4) out.push({ e: "🧯", t: `${stopped}連続失点を止めた`, d: `SET${setNo}` });
    if (s.winner === "us" && maxDef >= 4) out.push({ e: "⚡", t: `${maxDef}点差から逆転`, d: `SET${setNo}` });
    const tgt = (s.us > 20 || s.them > 20) ? 25 : 15; // 先取点数の推定(未保存の旧データ互換)
    if (s.winner === "us" && s.them >= tgt - 1 && s.us - s.them === 2) out.push({ e: "👑", t: "デュースを制した", d: `SET${setNo}` });
  });
  return out;
}

let pid = 0;

export default function MomentumCoach() {
  const [roster, setRoster] = useState(() => {
    const d = defaultRoster(); const saved = loadSavedRoster();
    if (saved?.us?.length === 6) d.us = saved.us.map(p => ({ pos: p.pos, name: p.name, no: p.no || "" }));
    return d;
  });
  const [bench, setBench] = useState(() => {
    const d = defaultBench(); const saved = loadSavedRoster();
    if (Array.isArray(saved?.bench)) d.us = saved.bench.map(p => ({ name: p.name || "", no: p.no || "" }));
    return d;
  });
  const [subsUsed, setSubsUsed] = useState({ us: 0, them: 0 }); // このセットの交代回数
  const [rosterMsg, setRosterMsg] = useState(null); // 名簿の保存/呼び出しのフィードバック(setup画面用)
  const [showExtras, setShowExtras] = useState({ us: false, them: false }); // 控え・リベロ登録の開閉
  const [showThem, setShowThem] = useState(false); // 相手チーム設定の開閉(既定=閉)
  const [lineup, setLineup] = useState(() => {
    const d = defaultLineup(); const saved = loadSavedRoster();
    if (Array.isArray(saved?.lineup) && saved.lineup.length === 6) d.us = saved.lineup.slice(0, 6);
    return d;
  });
  const [firstServe, setFirstServe] = useState("us");
  const [log, setLog] = useState([]);
  const [step, setStep] = useState(0);
  const [pending, setPending] = useState({});
  const [alert, setAlertS] = useState(null);
  const [verdict, setVerdict] = useState(null);
  const [verdicts, setVerdicts] = useState([]);
  const [judging, setJudging] = useState(false);
  const [timeout_, setTimeoutS] = useState(null);
  const [timeoutsLeft, setTimeoutsLeft] = useState(MAX_TIMEOUTS);
  const [mode, setMode] = useState("home");
  const [setTarget, setSetTarget] = useState(SET_TARGET); // セットの先取点数(15点制などに変更可)
  const [matchKind, setMatchKind] = useState("match"); // "match"=試合 / "scout"=観戦学習
  const [learnEntries, setLearnEntries] = useState(loadLearnEntries);
  const [learnApply, setLearnApply] = useState(true);
  const [apiKey, setApiKey] = useState(() => { try { return localStorage.getItem(API_KEY_KEY) || ""; } catch { return ""; } });
  const [subbing, setSubbing] = useState(null); // 選手交代フロー {team?, out?, name?}
  const [liberos, setLiberos] = useState(defaultLiberos); // チーム別リベロ登録(最大2名)
  const [libCover, setLibCover] = useState({ us: null, them: null }); // {li, pos}: liberos[team][li]がローテ位置posの選手をカバー中
  const [libFlow, setLibFlow] = useState(null); // リベロ操作フロー {team?, li?}
  const [forecastOpen, setForecastOpen] = useState(false); // 予報パネルの手動展開
  const [ticker, setTicker] = useState(null); // ライブ実況の最新1行
  const [selSlot, setSelSlot] = useState(null);
  const [editNames, setEditNames] = useState({ us: false, them: false });
  const [scoutRep, setScoutRep] = useState(null);
  const [scoutLoading, setScoutLoading] = useState(false);
  const [importMsg, setImportMsg] = useState(null);
  // ★AIフォームラボ
  const [formStatus, setFormStatus] = useState("idle"); // idle | loading | running
  const [formErr, setFormErr] = useState(null);
  const [mirror, setMirror] = useState(false);
  const [camFacing, setCamFacing] = useState("environment"); // スマホは外カメラをデフォルトに
  const [formSource, setFormSource] = useState(null); // "camera" | "file"
  const [formModel, setFormModel] = useState("lite"); // lite | full | heavy(カメラのリアルタイムはfps優先でlite)
  const [trackQuality, setTrackQuality] = useState(null); // "good" | "upper" | "partial"
  const [poseCount, setPoseCount] = useState(0); // 検出中の人数
  const modelRef = useRef(null); // 現在ロード済みのモデル名
  const tapRef = useRef(null); // 映像タップ位置(計測対象の切替指示)
  const [reps, setReps] = useState([]);
  const [liveM, setLiveM] = useState(null);
  const [formKind, setFormKind] = useState("スパイク");
  const [heightCm, setHeightCm] = useState("");
  const [formRefs, setFormRefs] = useState(loadFormRefs);
  const [formAdvice, setFormAdvice] = useState(null);
  const [formAdviceLoading, setFormAdviceLoading] = useState(false);
  const videoRef = useRef(null);
  const canvasRef = useRef(null);
  const landmarkerRef = useRef(null);
  const rafRef = useRef(0);
  const runningRef = useRef(false);
  const streamRef = useRef(null);
  const frameRef = useRef(null);
  const lastFileRef = useRef(null); // 直前に解析した動画(ボタン一つで再測定)
  const [hasLastFile, setHasLastFile] = useState(false);
  const [editingRef, setEditingRef] = useState(null); // 名前編集中のお手本 {id, label}
  const [dayStreak, setDayStreak] = useState(1); // 連続利用日数(ゲーミフィケーション)
  const [teamName, setTeamName] = useState(() => { try { return localStorage.getItem("vbmc_team") || "マイチーム"; } catch { return "マイチーム"; } });
  const [editingName, setEditingName] = useState(false);
  const [matchTitle, setMatchTitle] = useState(""); // 記録する試合のタイトル(任意)
  const [viewEntry, setViewEntry] = useState(null); // 学習データの詳細閲覧対象
  const [reportView, setReportView] = useState(null); // 保存済み試合の詳細レポート再表示対象(entry)
  const [setNo, setSetNo] = useState(1);
  const [setsWon, setSetsWon] = useState({ us: 0, them: 0 });
  const [archived, setArchived] = useState([]);
  const [setEnd, setSetEnd] = useState(null);
  const [menu, setMenu] = useState(null);
  const [menuLoading, setMenuLoading] = useState(false);
  const [story, setStory] = useState(null);
  const [storyLoading, setStoryLoading] = useState(false);
  const [voiceOn, setVoiceOn] = useState(false);
  const [flash, setFlash] = useState(null);
  const [particles, setParticles] = useState([]);
  const [shake, setShake] = useState(false);
  const judgedAt = useRef(-1);

  const labelOf = t => {
    if (t.libName) return `${t.team === "them" ? "相手" : ""}リベロ・${t.libName}`;
    if (t.unknown || t.idx == null || t.idx < 0) return `${t.team === "them" ? "相手" : ""}選手(不明)`;
    const p = roster[t.team]?.[t.idx];
    if (!p) return "?";
    return `${t.team === "them" ? "相手" : ""}${p.pos}・${pName(p)}`;
  };

  // ★学習済みパラメータ(蓄積データから算出、トグルで適用ON/OFF)
  const learned = useMemo(() => computeLearnedParams(learnEntries), [learnEntries]);
  const lp = learnApply ? learned : null;
  const toF = lp?.toFactor ?? 0.45;

  const rallies = log.filter(r => r.type === "rally");
  const us = rallies.filter(r => r.e === 1).length;
  const them = rallies.filter(r => r.e === -1).length;
  // 重い派生値はメモ化(タイムアウトの秒読みなど log と無関係な再描画では再計算しない)
  const series = useMemo(() => momentumSeries(log, toF), [log, toF]);
  const m = series[series.length - 1];
  const pct = ((Math.max(M_MIN, Math.min(M_MAX, m)) - M_MIN) / (M_MAX - M_MIN)) * 100;
  const threat = useMemo(() => assessThreat(log, us, them, labelOf, toF, setTarget), [log, toF, setTarget]); // eslint-disable-line
  const threatPct = Math.min(100, (threat.score / 5) * 100);

  const rot = deriveRotation(log, firstServe);
  const courtIdx = (team, slot) => lineup[team][(rot[team] + slot - 1) % 6];
  const serverOf = team => roster[team][courtIdx(team, 1)]; // サーバーは常に実選手(リベロはサーブしない)
  // ★リベロ: カバー中のローテ位置posが今どのコート枠(1..6)にいるか
  const slotOfPos = (team, pos) => ((pos - rot[team]) % 6 + 6) % 6 + 1;
  // そのslotにリベロが立っているか。後衛(P1/P5/P6)に居る時だけ。ただしP1は自チームサーブ時のみ実選手(リベロはサーブ不可)。
  // 前衛(2,3,4)は常に実選手。相手サーブ時(=自チームがレシーブ)はP1もリベロが守れる。
  const liberoCanStand = (team, slot) => (slot === 5 || slot === 6 || (slot === 1 && rot.serving !== team));
  const liberoAt = (team, slot) => {
    const c = libCover[team];
    if (!c) return null;
    const s = slotOfPos(team, c.pos);
    if (s !== slot || !liberoCanStand(team, slot)) return null;
    return liberos[team][c.li] || null;
  };

  // ★リアルタイム勝率(モンテカルロ、サーブ権+学習パラメータ+先取点数反映)
  const wp = useMemo(() => winProbSim(us, them, m, rot.serving, lp, setTarget), [log.length, lp, setTarget]); // eslint-disable-line

  // ★モメンタム予報: 蓄積ログから「崩れの型」をマイニングし、今の系列との一致度で崩壊リスクを予知
  const patterns = useMemo(() => mineMomentumPatterns(learnEntries.flatMap(e => (e.sets || []).map(s => s.log || []))), [learnEntries]);
  const lastRally = rallies[rallies.length - 1];
  const justLostServe = !!lastRally && lastRally.e === -1 && lastRally.servingAtStart === "us";
  const forecast = useMemo(
    () => (mode === "game" && !setEnd ? forecastCollapse(rallies.slice(-8), learnApply ? patterns : null, { dM: threat.dM, justLostServe }) : null),
    [log, learnApply, patterns, mode, setEnd] // eslint-disable-line
  );
  const cone = useMemo(
    () => (mode === "game" && !setEnd ? forecastCone(us, them, m, rot.serving, lp, 6) : null),
    [log.length, lp, mode, setEnd] // eslint-disable-line
  );


  // ★連続利用日数を記録(初回マウント時)。利用日を localStorage に貯めて連続日数を算出
  useEffect(() => {
    try {
      const today = new Date().toISOString().slice(0, 10);
      let days = JSON.parse(localStorage.getItem("vbmc_days") || "[]");
      if (!days.includes(today)) { days = [...days, today].slice(-90); localStorage.setItem("vbmc_days", JSON.stringify(days)); }
      const set = new Set(days); let s = 0; const d = new Date();
      for (; ;) { const k = d.toISOString().slice(0, 10); if (set.has(k)) { s++; d.setDate(d.getDate() - 1); } else break; }
      setDayStreak(s || 1);
    } catch { setDayStreak(1); }
  }, []);

  // ★プロフィール(ゲーミフィケーション): すべて実データ(記録試合・総ラリー・お手本・利用日)から算出
  const profile = useMemo(() => {
    const own = learnEntries.filter(e => e.source === "own").length;
    const pro = learnEntries.filter(e => e.source === "pro").length;
    const ralliesN = learned?.ralliesN || 0;
    const myRefs = formRefs.filter(r => !r.builtin).length;
    const exp = ralliesN + learnEntries.length * 60 + myRefs * 40;
    const level = Math.floor(exp / 300) + 1;
    const into = exp % 300, need = 300;
    const badges = [
      { id: "first", icon: "🎬", label: "初記録", got: learnEntries.length >= 1 },
      { id: "collector", icon: "📚", label: "収集家", got: learnEntries.length >= 5 },
      { id: "r100", icon: "💯", label: "100ラリー", got: ralliesN >= 100 },
      { id: "scout", icon: "📺", label: "観戦者", got: pro >= 1 },
      { id: "veteran", icon: "🏆", label: "10試合", got: learnEntries.length >= 10 },
      { id: "streak3", icon: "🔥", label: "3日継続", got: dayStreak >= 3 },
    ];
    return { own, pro, ralliesN, myRefs, exp, level, into, need, badges, got: badges.filter(b => b.got).length };
  }, [learnEntries, formRefs, learned, dayStreak]);
  const saveTeamName = v => { const t = v.trim() || "マイチーム"; setTeamName(t); try { localStorage.setItem("vbmc_team", t); } catch { /* noop */ } };

  const isDeuce = us >= setTarget - 1 && them >= setTarget - 1;
  const setPointUs = !setEnd && us >= setTarget - 1 && us - them >= 1;
  const setPointThem = !setEnd && them >= setTarget - 1 && them - us >= 1;

  // ★コーチの人格: 局面(デュース/セットポイント)>リスク>モメンタムの優先で表情とセリフを決定
  const coach = (() => {
    const risk = forecast?.risk ?? 0;
    const pick = (face, key) => { const pool = COACH_LINES[key]; return { face, line: pool[rallies.length % pool.length] }; };
    if (setPointThem) return pick("😤", "spThem");
    if (setPointUs) return pick("🤩", "spUs");
    if (isDeuce) return pick("😬", "deuce");
    if (risk >= 78) return pick("😱", "storm");
    if (risk >= 55) return pick("😰", "danger");
    if (m >= 2) return pick("🤩", "hot");
    if (m >= 0.7) return pick("😄", "good");
    if (m <= -1 || risk >= 35) return pick("🤔", "bad");
    return pick("🙂", "flat");
  })();

  let streakDisp = 0;
  for (let i = rallies.length - 1; i >= 0; i--) {
    if (!streakDisp) streakDisp = rallies[i].e;
    else if (Math.sign(streakDisp) === rallies[i].e) streakDisp += rallies[i].e;
    else break;
  }

  // ===== セット終了判定 =====
  useEffect(() => {
    if (mode !== "game" || setEnd) return;
    const last = log[log.length - 1];
    if (!last || last.type !== "rally") return;
    const winner = setWinner(us, them, setTarget);
    if (winner) {
      setAlertS(null); setVerdict(null);
      setSetEnd({ winner });
      if (winner === "us") {
        const burst = Array.from({ length: 40 }, () => ({
          id: ++pid, x: 10 + Math.random() * 80,
          dx: (Math.random() - 0.5) * 320, dy: -(180 + Math.random() * 380),
          rot: (Math.random() - 0.5) * 720, size: 18 + Math.random() * 22,
          emoji: ["🏐", "🎉", "✨", "🏆", "🔥", "⭐"][Math.floor(Math.random() * 6)],
          dur: 1.2 + Math.random() * 1.0,
        }));
        setParticles(p => [...p, ...burst]);
        setTimeout(() => setParticles(p => p.filter(q => !burst.includes(q))), 2600);
      }
    }
  }, [log]); // eslint-disable-line

  // ===== 2段階AI判定 =====
  useEffect(() => {
    if (alert || timeout_ || judging || mode !== "game" || setEnd) return;
    if (matchKind === "scout") return; // 観戦学習モードはTO判定なし(記録に専念)
    const last = log[log.length - 1];
    if (!last || last.type !== "rally") return;
    if (setWinner(us, them, setTarget)) return;
    if (last.e === 1) { setVerdict(null); return; }
    if (threat.score < CANDIDATE_THRESHOLD) return;
    if (judgedAt.current === log.length) return;
    judgedAt.current = log.length;
    setJudging(true);
    const ctx = { us, them, timeoutsLeft, m, dM: threat.dM, streak: threat.streak, score: threat.score, factors: threat.factors, recent: rallies.slice(-8), labelOf, serving: rot.serving, wp, learnNote: lp?.note, target: setTarget, apiKey };
    judgeWithLLM(ctx).then(v => {
      const result = v || localVerdict(threat, benchFacts());
      setJudging(false);
      const rec = { atIndex: log.length, alert: result.alert, urgency: result.urgency, reason: result.reason, us, them, m: +m.toFixed(2), action: result.alert ? "pending" : "hold" };
      setVerdicts(vs => [...vs, rec]);
      if (result.alert && timeoutsLeft > 0) {
        setAlertS({ ...result, recIndex: log.length });
        if (voiceOn) speak(`タイムアウト推奨。${result.reason}`);
      } else setVerdict(result);
    });
  }, [log]); // eslint-disable-line

  useEffect(() => {
    if (!timeout_ || timeout_.sec <= 0) return;
    const t = setTimeout(() => setTimeoutS(s => s && { ...s, sec: s.sec - 1 }), 1000);
    return () => clearTimeout(t);
  }, [timeout_]);

  const celebrate = (e) => {
    setFlash(e === 1 ? "win" : "lose");
    setTimeout(() => setFlash(null), 600);
    if (e === -1) { setShake(true); setTimeout(() => setShake(false), 450); }
    const emojis = e === 1 ? ["🏐", "✨", "🔥", "⭐", "💙"] : ["💧", "🌧", "💔"];
    const burst = Array.from({ length: e === 1 ? 16 : 8 }, () => ({
      id: ++pid, x: 50 + (Math.random() - 0.5) * 30,
      dx: (Math.random() - 0.5) * 220, dy: -(120 + Math.random() * 260),
      rot: (Math.random() - 0.5) * 540, size: 16 + Math.random() * 18,
      emoji: emojis[Math.floor(Math.random() * emojis.length)], dur: 0.9 + Math.random() * 0.7,
    }));
    setParticles(p => [...p, ...burst]);
    setTimeout(() => setParticles(p => p.filter(q => !burst.includes(q))), 1800);
  };

  // ラリー確定: ローテと勝率のスナップショットを記録(→ ローテ別分析・勝率曲線・ターニングポイント抽出)
  const commitRally = (pendingObj, target) => {
    const newUs = us + (pendingObj.e === 1 ? 1 : 0);
    const newThem = them + (pendingObj.e === -1 ? 1 : 0);
    const newM = ALPHA * m + pendingObj.w * pendingObj.e;
    const wpAfter = winProbSim(newUs, newThem, newM, pendingObj.e === 1 ? "us" : "them", lp, setTarget);
    setLog(l => [...l, {
      type: "rally", ...pendingObj, target, t: Date.now(),
      rotUs: rot.us % 6, rotThem: rot.them % 6, servingAtStart: rot.serving,
      wp: +wpAfter.toFixed(3), wpBefore: +wp.toFixed(3),
    }]);
    // ★ライブ実況: プレー内容+選手名でセリフを生成(同一プレーは「今日n本目!」を加算)
    const pools = TICKER_LINES[pendingObj.e === 1 ? "win" : "lose"][pendingObj.play];
    if (pools) {
      let line = pools[(newUs + newThem) % pools.length].replace("{n}", labelOf(target));
      if (pendingObj.e === 1 && target.team === "us") {
        const k = rallies.filter(r => r.e === 1 && r.play === pendingObj.play && tKey(r.target) === tKey(target)).length + 1;
        if (k >= 2) line += ` 今日${k}本目!`;
      }
      setTicker(line);
    }
    celebrate(pendingObj.e);
    setPending({}); setStep(0);
  };

  const tap1 = e => { setPending({ e }); setStep(1); };
  const tap2 = p => {
    // ★学習済みのW_t補正があれば自動適用(連続失点の引き金プレーを重く)
    const effW = (learnApply && learned?.weights?.[p.label]) || p.w;
    const next = { ...pending, play: p.label, w: effW };
    if (p.autoServer === "us") return commitRally(next, { team: "us", idx: courtIdx("us", 1) });
    if (p.autoServer === "them") return commitRally(next, { team: "them", idx: courtIdx("them", 1) });
    setPending(next); setStep(2);
  };
  const tap3 = (team, idx, libName) => commitRally(pending, libName ? { team, idx, libName } : { team, idx });

  const undo = () => {
    judgedAt.current = -1; setVerdict(null);
    const last = log[log.length - 1];
    if (!last) return;
    // 交代の取り消しはコート配置も元に戻す / 自チームTOの取り消しは残TOを返す
    if (last.type === "sub") setLineup(lu => ({ ...lu, [last.team]: lu[last.team].map(i => i === last.in ? last.out : i) }));
    if (last.type === "timeout" && (last.team ?? "us") === "us") setTimeoutsLeft(n => Math.min(MAX_TIMEOUTS, n + 1));
    setLog(l => l.slice(0, -1));
  };
  const benchFacts = () => buildBenchFacts(rallies, labelOf, { us, them, target: setTarget });
  const takeTimeout = () => {
    setVerdicts(vs => vs.map(v => v.atIndex === alert?.recIndex ? { ...v, action: "taken" } : v));
    setLog(l => [...l, { type: "timeout", team: "us", t: Date.now() }]);
    setTimeoutsLeft(n => n - 1);
    const advice = alert?.advice || null; // Claudeが作った助言がある時だけ。無ければ記録された事実を出す
    const facts = advice ? null : benchFacts();
    setTimeoutS({ advice, facts, sec: 30 });
    if (voiceOn) speak(advice || facts.join("。")); // ★30秒間に音声で読み上げ(画面を見せながら耳でも伝わる)
    setAlertS(null); setVerdict(null);
  };
  // ★手動タイムアウト(どちらのチームが取ったかを記録 → TO効果の学習データになる)
  const manualTimeoutUs = () => {
    if (timeoutsLeft <= 0) return;
    setLog(l => [...l, { type: "timeout", team: "us", t: Date.now() }]);
    setTimeoutsLeft(n => n - 1);
    const facts = benchFacts();
    setTimeoutS({ facts, sec: 30 });
    if (voiceOn) speak(facts.join("。"));
    setAlertS(null); setVerdict(null);
  };
  const manualTimeoutThem = () => { setLog(l => [...l, { type: "timeout", team: "them", t: Date.now() }]); setTicker("相手ベンチがタイムアウト。うちの流れを嫌がったか。"); };
  // ★選手交代: 控えから選手を投入しコート上の枠を差し替える。公式ルール(1セット6回上限)をチェック。
  // pickIn = { name, no, benchIdx?, backToIdx? }。backToIdxは「元の選手を戻す」再入場(既存ロスター枠)。
  const confirmSub = (pick) => {
    const { team, out } = subbing;
    const pickIn = pick || subbing.pickIn;
    // 名前または背番号のどちらかがあれば交代可(番号だけの選手=再入場も通す)
    if (!pickIn || (!pickIn.name?.trim() && !String(pickIn.no ?? "").trim())) return;
    if (subsUsed[team] >= MAX_SUBS) { setTicker(`${team === "us" ? "自チーム" : "相手"}は交代枠をすべて使い切っています(${MAX_SUBS}回)。`); return; }
    let inIdx;
    if (typeof pickIn.backToIdx === "number") {
      inIdx = pickIn.backToIdx; // 既存の選手が再入場(ロスター枠を再利用)
    } else {
      const pos = roster[team][out].pos;
      inIdx = roster[team].length;
      setRoster(r => ({ ...r, [team]: [...r[team], { pos, name: (pickIn.name || "").trim(), no: pickIn.no || "" }] }));
    }
    setLineup(l => ({ ...l, [team]: l[team].map(i => i === out ? inIdx : i) }));
    setLog(l => [...l, { type: "sub", team, out, in: inIdx, t: Date.now() }]);
    setSubsUsed(s => ({ ...s, [team]: s[team] + 1 }));
    // 控えから投入した選手はベンチから外す(ダブり投入防止)
    if (typeof pickIn.benchIdx === "number")
      setBench(b => ({ ...b, [team]: b[team].filter((_, i) => i !== pickIn.benchIdx) }));
    setTicker(team === "us" ? `メンバーチェンジ。${pName({ name: (pickIn.name || "").trim(), no: pickIn.no })}、投入!` : "相手がメンバーチェンジ。何か仕掛けてくるぞ。");
    setSubbing(null);
  };
  const dismiss = () => {
    setVerdicts(vs => vs.map(v => v.atIndex === alert?.recIndex ? { ...v, action: "ignored" } : v));
    setVerdict({ ...alert, alert: false, reason: "ベンチ判断で温存", dismissed: true });
    setAlertS(null);
  };

  const archiveCurrent = (winner) => {
    setArchived(a => [...a, { log, verdicts, us, them, winner, setNo }]);
    setSetsWon(s => ({ ...s, [winner]: s[winner] + 1 }));
  };
  const resetForNewSet = () => {
    setLog([]); setVerdicts([]); setTimeoutsLeft(MAX_TIMEOUTS);
    judgedAt.current = -1; setVerdict(null); setAlertS(null);
    setSetNo(n => n + 1); setSetEnd(null); setForecastOpen(false); setTicker(null);
    setFirstServe(f => f === "us" ? "them" : "us");
    setLibCover({ us: null, them: null }); setLibFlow(null); // ローテは毎セット初期化→リベロ割当もリセット(登録名は保持)
    setSubsUsed({ us: 0, them: 0 }); setSubbing(null); // 交代枠は毎セットリセット
  };
  const nextSet = () => { archiveCurrent(setEnd.winner); resetForNewSet(); setMode("setup"); };
  // ★試合終了時、自動でAI学習データに保存(試合モード=own / 観戦モード=pro)
  const finishMatch = () => {
    const finalSets = [...archived, { log, verdicts, us, them, winner: setEnd.winner, setNo }];
    const dateLabel = new Date().toLocaleDateString("ja-JP", { month: "numeric", day: "numeric" });
    const def = matchKind === "scout" ? `観戦記録 ${dateLabel}` : `試合 ${dateLabel}`;
    const entry = {
      id: Date.now(), savedAt: new Date().toISOString(),
      source: matchKind === "scout" ? "pro" : "own",
      label: matchTitle.trim() || def,
      sets: finalSets.map(s => ({ setNo: s.setNo, us: s.us, them: s.them, winner: s.winner, log: s.log })),
      roster, lineup, liberos, bench,
    };
    setLearnEntries(es => { const n = [...es, entry]; saveLearnEntries(n); return n; });
    archiveCurrent(setEnd.winner); resetForNewSet(); setMode("report"); // タイトルはシェア画像用に保持(ホーム遷移でクリア)
  };
  const undoFromSetEnd = () => { setSetEnd(null); undo(); };

  const goHome = () => {
    setLog([]); setVerdicts([]); setArchived([]); setSetsWon({ us: 0, them: 0 });
    setSetNo(1); setTimeoutsLeft(MAX_TIMEOUTS); setSetEnd(null);
    judgedAt.current = -1; setVerdict(null); setAlertS(null);
    setMenu(null); setStory(null); setSelSlot(null); setSubbing(null); setForecastOpen(false); setMatchTitle(""); setTicker(null);
    setLiberos(defaultLiberos()); setLibCover({ us: null, them: null }); setLibFlow(null);
    // 交代で追加した枠を落として保存済み名簿(なければ既定)に戻す。控え・交代枠もリセット。
    const d = defaultRoster(); const saved = loadSavedRoster();
    if (saved?.us?.length === 6) d.us = saved.us.map(p => ({ pos: p.pos, name: p.name, no: p.no || "" }));
    const dl = defaultLineup();
    if (Array.isArray(saved?.lineup) && saved.lineup.length === 6) dl.us = saved.lineup.slice(0, 6);
    setRoster(d); setLineup(dl);
    setBench({ us: Array.isArray(saved?.bench) ? saved.bench.map(p => ({ name: p.name || "", no: p.no || "" })) : [], them: [] });
    setSubsUsed({ us: 0, them: 0 }); setRosterMsg(null);
    setShowThem(false); setShowExtras({ us: false, them: false });
    setReportView(null); setMode("home");
  };

  // ★保存済み試合の詳細レポートを再表示: entryを現在状態に読み込み、report画面を開く
  const openSavedReport = (entry) => {
    const sets = (entry.sets || []).map(s => ({ log: s.log || [], verdicts: [], us: s.us || 0, them: s.them || 0, winner: s.winner, setNo: s.setNo }));
    setArchived(sets);
    setLog([]); setVerdicts([]); setSetEnd(null); setTicker(null); setForecastOpen(false);
    if (entry.roster) setRoster(entry.roster);
    if (entry.lineup) setLineup(entry.lineup);
    setLiberos(entry.liberos || defaultLiberos());
    setBench(entry.bench || defaultBench());
    setSetsWon({ us: sets.filter(s => s.winner === "us").length, them: sets.filter(s => s.winner === "them").length });
    setViewEntry(null); setReportView(entry); setMode("report");
  };

  // ★自チームの名簿(先発6人+控え)を端末に保存 → 次回も呼び出せる
  const saveRoster = () => {
    try {
      localStorage.setItem(ROSTER_KEY, JSON.stringify({
        us: roster.us.slice(0, 6).map(p => ({ pos: p.pos, name: p.name, no: p.no || "" })),
        lineup: Array.isArray(lineup.us) ? lineup.us.slice(0, 6) : null, // ローテ配置(ポジション)も保存
        bench: bench.us.filter(p => p.name?.trim()).map(p => ({ name: p.name.trim(), no: p.no || "" })),
      }));
    } catch { /* 容量超過等は無視 */ }
  };

  const deleteEntry = id => setLearnEntries(es => { const n = es.filter(e => e.id !== id); saveLearnEntries(n); return n; });
  // ★すでに端末内にある重複試合を整理(同じid/同じ中身は最初の1件だけ残す)
  const dedupeEntries = () => {
    const ids = new Set(), sigs = new Set(), keep = [];
    for (const x of learnEntries) {
      const sg = entrySig(x);
      if (ids.has(String(x.id)) || (sg && sigs.has(sg))) continue;
      ids.add(String(x.id)); if (sg) sigs.add(sg); keep.push(x);
    }
    const removed = learnEntries.length - keep.length;
    if (removed) { setLearnEntries(keep); saveLearnEntries(keep); }
    setImportMsg(removed ? `✓ 重複していた${removed}件を整理しました` : "✓ 重複はありませんでした");
  };

  // ★学習データのインポート(このアプリのエクスポートJSON or 学習バンドル)
  const handleImport = e => {
    const file = e.target.files?.[0];
    if (!file) return;
    const reader = new FileReader();
    reader.onload = () => {
      try {
        const data = JSON.parse(reader.result);
        let added = [];
        if (data.type === "vbmc-learning" && Array.isArray(data.entries)) added = data.entries;
        else if (Array.isArray(data.sets)) {
          const firstT = data.sets.flatMap(s => s.log || []).find(r => r.type === "rally")?.t;
          added = [{
            id: firstT ? `m${firstT}` : Date.now(), // 中身由来の安定ID → 同じファイルを再インポートしても重複しない
            savedAt: data.exportedAt || new Date().toISOString(), source: "pro",
            label: file.name.replace(/\.json$/i, ""),
            sets: data.sets.map(s => ({
              setNo: s.setNo, winner: s.winner, log: s.log || [],
              us: +String(s.score).split("-")[0] || 0, them: +String(s.score).split("-")[1] || 0,
            })),
            roster: data.roster, lineup: data.lineup,
          }];
        }
        if (added.length) {
          // ★重複排除: 同じid、または同じ中身(最初のラリー時刻+ラリー数)の試合は取り込まない
          const cur = learnEntries;
          const ids = new Set(cur.map(x => String(x.id)));
          const sigs = new Set(cur.map(entrySig).filter(Boolean));
          const fresh = [];
          for (const x of added) {
            const sg = entrySig(x);
            if (ids.has(String(x.id)) || (sg && sigs.has(sg))) continue;
            ids.add(String(x.id)); if (sg) sigs.add(sg);
            fresh.push(x);
          }
          const skipped = added.length - fresh.length;
          if (fresh.length) setLearnEntries(es => { const n = [...es, ...fresh]; saveLearnEntries(n); return n; });
          setImportMsg(fresh.length
            ? `✓ ${fresh.length}件を追加しました${skipped ? `(${skipped}件は取り込み済みのためスキップ)` : ""}`
            : `✓ すべて取り込み済みでした(${skipped}件スキップ・重複なし)`);
        } else setImportMsg("⚠ 対応していない形式です(このアプリのエクスポートJSONを指定してください)");
      } catch { setImportMsg("⚠ 読み込みに失敗しました"); }
    };
    reader.readAsText(file);
    e.target.value = "";
  };

  const exportLearn = () => {
    const blob = new Blob([JSON.stringify({ type: "vbmc-learning", exportedAt: new Date().toISOString(), entries: learnEntries }, null, 2)], { type: "application/json" });
    const a = document.createElement("a");
    a.href = URL.createObjectURL(blob);
    a.download = `volleyball_learning_${Date.now()}.json`;
    a.click();
  };
  // ★研究用: TO効果の分析CSVを書き出す
  const exportAnalysisCsv = () => {
    const csv = buildAnalysisCsv(learnEntries);
    const blob = new Blob([csv], { type: "text/csv;charset=utf-8" });
    const a = document.createElement("a");
    a.href = URL.createObjectURL(blob);
    a.download = `volleyball_TO_analysis_${Date.now()}.csv`;
    a.click();
  };
  // ★研究用(Q1): 流れ指標の予測力を検証するCSVを書き出す
  const exportMomentumCsv = () => {
    const csv = buildMomentumCsv(learnEntries);
    const blob = new Blob([csv], { type: "text/csv;charset=utf-8" });
    const a = document.createElement("a");
    a.href = URL.createObjectURL(blob);
    a.download = `volleyball_momentum_analysis_${Date.now()}.csv`;
    a.click();
  };

  // ★AI戦術レポート(学習データの統計→LLMで戦術知見化)
  const genScout = async () => {
    if (!learned) return;
    setScoutLoading(true);
    const lossTxt = Object.entries(learned.lossPlays).sort((a, b) => b[1] - a[1]).map(([k, v]) => `${k}${v}本`).join("、");
    const summary = `${learned.note} / 失点内訳: ${lossTxt}${learned.byServerN ? ` / サーブ順別得失点差: ${learned.byServer.map((s, i) => `${roster.us[i].name}${s.won - s.lost >= 0 ? "+" : ""}${s.won - s.lost}`).join("、")}` : ""}`;
    const r = await scoutReport(summary, apiKey);
    setScoutRep(r || { title: "データ蓄積中", points: ["学習データをさらに蓄積すると、より具体的な戦術レポートを生成できます。観戦学習モードでプロや春高の試合を記録しましょう。"] });
    setScoutLoading(false);
  };

  // ===== ★AIフォームラボ: 骨格解析エンジン =====
  const stopForm = () => {
    runningRef.current = false;
    cancelAnimationFrame(rafRef.current);
    // 確定前に溜まっている検出があれば最後に記録(動画終了直後の打撃を取りこぼさない)
    const fs = frameRef.current;
    if (fs && fs.pending) { const p = fs.pending; fs.pending = null; setReps(rs => [...rs, { ...p, score: repScore(p), t: Date.now() }].slice(-30)); }
    streamRef.current?.getTracks().forEach(t => t.stop());
    streamRef.current = null;
    const v = videoRef.current;
    if (v) { v.onended = null; try { v.pause(); } catch { /* noop */ } }
    setFormStatus("idle"); setLiveM(null); setTrackQuality(null); setPoseCount(0);
  };

  const ensureLandmarker = async () => {
    if (landmarkerRef.current && modelRef.current === formModel) return landmarkerRef.current;
    setFormStatus("loading");
    if (landmarkerRef.current) { try { landmarkerRef.current.close(); } catch { /* noop */ } landmarkerRef.current = null; }
    const vision = await import(/* webpackIgnore: true */ `${MP_URL}/vision_bundle.mjs`);
    const files = await vision.FilesetResolver.forVisionTasks(`${MP_URL}/wasm`);
    const opts = delegate => ({
      baseOptions: { modelAssetPath: POSE_MODELS[formModel], delegate },
      runningMode: "VIDEO", numPoses: 4, // 複数人検出: タップで計測対象を選べるように
      minPoseDetectionConfidence: 0.5, minPosePresenceConfidence: 0.5, minTrackingConfidence: 0.5,
    });
    try {
      landmarkerRef.current = await vision.PoseLandmarker.createFromOptions(files, opts("GPU"));
    } catch {
      // GPU非対応端末はCPUにフォールバック
      landmarkerRef.current = await vision.PoseLandmarker.createFromOptions(files, opts("CPU"));
    }
    modelRef.current = formModel;
    return landmarkerRef.current;
  };

  // 複数人を描画: 計測対象は緑+関節点、それ以外は薄いグレー(タップで切替可能なことが視覚的に分かる)
  const drawPoses = (poses, selIdx, selPts) => {
    const cv = canvasRef.current, v = videoRef.current;
    if (!cv || !v || !v.videoWidth) return;
    if (cv.width !== v.videoWidth) { cv.width = v.videoWidth; cv.height = v.videoHeight; }
    const ctx = cv.getContext("2d");
    ctx.clearRect(0, 0, cv.width, cv.height);
    const paint = (lm, stroke, lw, dots) => {
      ctx.strokeStyle = stroke; ctx.lineWidth = lw;
      POSE_LINKS.forEach(([a, b]) => {
        ctx.beginPath();
        ctx.moveTo(lm[a].x * cv.width, lm[a].y * cv.height);
        ctx.lineTo(lm[b].x * cv.width, lm[b].y * cv.height);
        ctx.stroke();
      });
      if (dots) {
        ctx.fillStyle = "#FFC83D";
        [0, 11, 12, 13, 14, 15, 16, 23, 24, 25, 26, 27, 28].forEach(i => {
          ctx.beginPath(); ctx.arc(lm[i].x * cv.width, lm[i].y * cv.height, Math.max(3, cv.width / 160), 0, Math.PI * 2); ctx.fill();
        });
      }
    };
    (poses || []).forEach((lm, i) => { if (i !== selIdx) paint(lm, "rgba(138,150,184,.4)", Math.max(1.5, cv.width / 320), false); });
    if (selIdx >= 0 && poses?.[selIdx]) paint(selPts ?? poses[selIdx], "#46d68c", Math.max(2, cv.width / 220), true);
  };

  // 1フレームごとの計測+スイング自動検出(状態機械)。返り値は描画用の平滑化済み骨格
  // lm=2D正規化座標(描画・打点・ジャンプ用) / wl=3Dワールド座標(肘・膝角度と振り速度用。視点依存を低減)
  const processFrame = (lm, wl, tMs) => {
    const fs = frameRef.current;
    // 実効fps(EMA)。低fps時の精度低下をユーザーが把握できるよう表示する
    let dt = 1 / 30;
    if (fs.lastT != null && tMs > fs.lastT) {
      const inst = 1000 / (tMs - fs.lastT);
      fs.fps = fs.fps ? fs.fps * 0.9 + inst * 0.1 : inst;
      dt = Math.min(0.1, Math.max(0.005, (tMs - fs.lastT) / 1000)); // 一時停止後の巨大dtをクランプ
    }
    fs.lastT = tMs;
    // ★検出クラスタの確定: 統合窓を過ぎて次の動作が来なければ、溜めていた代表1本を記録
    if (fs.pending && tMs - fs.pendingT > SWING_MERGE_MS) {
      const p = fs.pending; fs.pending = null;
      setReps(rs => [...rs, { ...p, score: repScore(p), t: Date.now() }].slice(-30));
    }
    // ★One Euro Filterで2D骨格を平滑化(速度適応:静止時はジッタ除去、速いスイングは潰さない)
    if (!fs.smooth) { fs.smooth = lm.map(p => ({ x: p.x, y: p.y })); fs.d2 = lm.map(() => ({ x: 0, y: 0 })); }
    else lm.forEach((p, i) => {
      const s = fs.smooth[i], d = fs.d2[i];
      const rx = oeStep(s.x, d.x, p.x, dt); s.x = rx.v; d.x = rx.d;
      const ry = oeStep(s.y, d.y, p.y, dt); s.y = ry.v; d.y = ry.d;
    });
    const pts = fs.smooth;

    // ★3Dワールド座標も同様にOne Euroで平滑化(肘・膝角度・振り速度を視点非依存で計測)
    let w = null;
    if (wl) {
      if (!fs.smoothW) { fs.smoothW = wl.map(p => ({ x: p.x, y: p.y, z: p.z })); fs.d3 = wl.map(() => ({ x: 0, y: 0, z: 0 })); }
      else wl.forEach((p, i) => {
        const s = fs.smoothW[i], d = fs.d3[i];
        const rx = oeStep(s.x, d.x, p.x, dt); s.x = rx.v; d.x = rx.d;
        const ry = oeStep(s.y, d.y, p.y, dt); s.y = ry.v; d.y = ry.d;
        const rz = oeStep(s.z, d.z, p.z, dt); s.z = rz.v; d.z = rz.d;
      });
      w = fs.smoothW;
    }

    // ★可視性ゲート(上半身/下半身を分離):
    // スパイクのインパクト瞬間は脚の検出信頼度が落ちやすい(ブレ・ネット遮蔽)。
    // 一律に計測を止めるとスイングを取り逃すため、スイング検出は鼻+手首が見えていれば継続し、
    // 脚が見えない間だけ膝・ジャンプ・身長スケールを直前の有効値で代用する。
    const visOf = i => lm[i].visibility ?? 1;
    const upperOk = Math.min(visOf(0), Math.max(visOf(15), visOf(16))) > 0.35;
    const lowerOk = Math.min(visOf(25), visOf(26), visOf(27), visOf(28)) > 0.35;
    const quality = upperOk && lowerOk ? "good" : upperOk ? "upper" : "partial";
    if (fs.lastQ !== quality) { fs.lastQ = quality; setTrackQuality(quality); }
    if (!upperOk) { fs.prevWrist = null; return pts; }

    const noseY = pts[0].y;
    if (lowerOk) {
      const ankleY = (pts[27].y + pts[28].y) / 2;
      fs.bodyH2d = Math.max(0.1, ankleY - noseY); // 鼻〜足首の正規化身長(2D・上下方向の指標用)
    }
    const bodyH = fs.bodyH2d ?? Math.max(0.1, (pts[27].y + pts[28].y) / 2 - noseY);
    const hipY = (pts[23].y + pts[24].y) / 2;
    // 角度・速度は3D座標を優先(真横以外からでも潰れない)。3Dが無い場合のみ2Dにフォールバック
    const A = w ?? pts;
    const kneeNow = Math.min(angleDeg(A[23], A[25], A[27]), angleDeg(A[24], A[26], A[28]));
    const knee = lowerOk ? kneeNow : (fs.kneeWin.length ? fs.kneeWin[fs.kneeWin.length - 1].knee : kneeNow);
    const rightUp = pts[16].y < pts[15].y;
    const wrist = rightUp ? pts[16] : pts[15];
    const elbow = rightUp ? angleDeg(A[12], A[14], A[16]) : angleDeg(A[11], A[13], A[15]);
    const wristH = (noseY - wrist.y) / bodyH; // 手首が鼻よりどれだけ上か(身長比)
    // 振り速度: 3D移動距離を3D身長(鼻〜足首中点)で正規化 → 単位は従来どおり「身長比/秒」
    const wristA = rightUp ? A[16] : A[15];
    if (w && lowerOk) fs.scaleW = Math.max(0.3, dist3(w[0], { x: (w[27].x + w[28].x) / 2, y: (w[27].y + w[28].y) / 2, z: (w[27].z + w[28].z) / 2 }));
    const scale = w ? (fs.scaleW ?? 1.5) : bodyH;
    let speed = 0;
    if (fs.prevWrist && tMs > fs.prevT) speed = dist3(wristA, fs.prevWrist) / scale / ((tMs - fs.prevT) / 1000);
    fs.prevWrist = { x: wristA.x, y: wristA.y, z: wristA.z }; fs.prevT = tMs;
    // 直近2秒の最小膝角度(助走の沈み込み)。脚が見えているフレームのみ採用
    if (lowerOk) {
      fs.kneeWin.push({ t: tMs, knee: kneeNow });
      while (fs.kneeWin.length && tMs - fs.kneeWin[0].t > 2000) fs.kneeWin.shift();
    }
    // 直近1.2秒の肘角度(テイクバック=振り始め前に肘をどこまで曲げて引けたか)
    fs.elbowWin.push({ t: tMs, elbow });
    while (fs.elbowWin.length && tMs - fs.elbowWin[0].t > 1200) fs.elbowWin.shift();
    // 腰の基準線(立位)→ ジャンプ量。腰(hip)さえ見えていれば測る
    // (高く跳んで足元が画面外でも計測できる。以前は脚必須で"跳べる人ほど0"になっていた)
    const hipOk = Math.min(visOf(23), visOf(24)) > 0.4;
    if (hipOk) {
      if (fs.hipBase === null) fs.hipBase = hipY;
      if (fs.state === "idle") fs.hipBase = fs.hipBase * 0.95 + hipY * 0.05;
    }
    const jump = hipOk && fs.hipBase !== null ? Math.max(0, (fs.hipBase - hipY) / bodyH) : 0;

    if (fs.state === "idle" && wristH > 0.05 && tMs - fs.lastRepAt > 800) {
      fs.state = "swing";
      fs.rep = {
        startT: tMs, maxWristH: wristH, elbowAtMax: elbow, maxSpeed: speed, maxJump: jump,
        minKnee: fs.kneeWin.length ? Math.min(...fs.kneeWin.map(k => k.knee)) : 150,
        minElbow: Math.min(...fs.elbowWin.map(e => e.elbow)), // テイクバックは振り始め前の窓から取る
      };
    } else if (fs.state === "swing") {
      const r = fs.rep;
      if (wristH > r.maxWristH) { r.maxWristH = wristH; r.elbowAtMax = elbow; }
      r.maxSpeed = Math.max(r.maxSpeed, speed);
      r.maxJump = Math.max(r.maxJump, jump);
      r.minElbow = Math.min(r.minElbow, elbow);
      if (wristH < -0.02) { // 手首が鼻の下に戻った=スイング終了
        fs.state = "idle"; fs.lastRepAt = tMs;
        // ★誤検出フィルタ: 高さ(打点に届いた)+速度(振った)+持続時間(瞬間ノイズでない)を満たすものだけ採用
        // → 「ただ手を挙げただけ」「一瞬の検出ブレ」はカウントしない。速度1.2は低fps端末でも本物のスイングを通す値
        if (r.maxWristH > 0.10 && r.maxSpeed >= 0.5 && tMs - r.startT >= 120) {
          // 統合窓内に複数検出されたら、最も高く到達した1本(=ボールを打つ瞬間)だけを代表に残す。
          // これで助走のバックスイングは別カウントされず、打撃の1本だけが採点される。
          if (!fs.pending || r.maxWristH > fs.pending.maxWristH) fs.pending = r;
          fs.pendingT = tMs;
        }
        fs.rep = null;
      }
    }
    if (++fs.frame % 5 === 0) setLiveM({ knee: Math.round(knee), elbow: Math.round(elbow), wristH, jump, fps: Math.round(fs.fps || 0) });
    return pts;
  };

  const startForm = async (source, file, facing = camFacing) => {
    try {
      setFormErr(null);
      await ensureLandmarker();
      // 既存ループ・ストリームを止めてから開始(カメラ切替時の二重ループ防止)
      runningRef.current = false;
      cancelAnimationFrame(rafRef.current);
      const v = videoRef.current;
      streamRef.current?.getTracks().forEach(t => t.stop());
      if (source === "camera") {
        const stream = await navigator.mediaDevices.getUserMedia({
          video: { facingMode: { ideal: facing }, width: { ideal: 960 }, height: { ideal: 540 } },
          audio: false,
        });
        v.srcObject = stream; streamRef.current = stream;
        setMirror(facing === "user"); // 内カメラのみ鏡映しにする
      } else {
        if (file) { lastFileRef.current = file; setHasLastFile(true); } // 再測定用に直前の動画を保持
        const f = file || lastFileRef.current;
        if (!f) { setFormErr("再生する動画がありません。動画ファイルを選んでください。"); setFormStatus("idle"); return; }
        v.srcObject = null; v.src = URL.createObjectURL(f); setMirror(false);
      }
      setFormSource(source);
      v.onended = source === "file" ? () => stopForm() : null; // 動画終了で自動停止
      await v.play();
      // ★動画ファイルはスロー再生で解析(1コマあたりの推論時間を確保して取りこぼしを防ぐ)
      v.playbackRate = source === "file" ? 0.6 : 1.0;
      frameRef.current = { state: "idle", lastRepAt: -1e9, hipBase: null, kneeWin: [], elbowWin: [], prevWrist: null, prevT: 0, rep: null, frame: 0, smooth: null, smoothW: null, lastQ: null, fps: 0, lastT: null, bodyH2d: null, scaleW: null, selCenter: null, lastN: 0, pending: null, pendingT: 0 };
      tapRef.current = null;
      runningRef.current = true;
      setTrackQuality(null);
      setFormStatus("running");
      // ★動画ファイルは各フレームを正確に1回ずつ処理(コマ落ち・重複防止)。カメラは描画レートに同期
      const useRVFC = source === "file" && "requestVideoFrameCallback" in HTMLVideoElement.prototype;
      const step = () => {
        if (!runningRef.current) return;
        const vid = videoRef.current;
        if (vid && vid.readyState >= 2 && !vid.paused && !vid.ended) {
          try {
            const now = performance.now();
            // 計測時刻: 動画はメディア時間(スロー再生でも実速度の動きとして計測)、カメラは実時間
            const tMs = vid.srcObject ? now : vid.currentTime * 1000;
            const res = landmarkerRef.current.detectForVideo(vid, now);
            const poses = res.landmarks || [];
            const fs = frameRef.current;
            if (fs.lastN !== poses.length) { fs.lastN = poses.length; setPoseCount(poses.length); }
            // ★計測対象の選択: タップ位置優先 → 前フレームの対象を追跡 → 初期値は最も大きく映っている人
            let selIdx = -1;
            if (poses.length) {
              const centers = poses.map(lm => ({ x: (lm[11].x + lm[12].x + lm[23].x + lm[24].x) / 4, y: (lm[11].y + lm[12].y + lm[23].y + lm[24].y) / 4 }));
              const nearest = p => centers.reduce((best, c, i) => { const d = Math.hypot(c.x - p.x, c.y - p.y); return d < best.d ? { i, d } : best; }, { i: 0, d: Infinity }).i;
              if (tapRef.current) {
                selIdx = nearest(tapRef.current); tapRef.current = null;
                // 対象切替: 前の人の計測状態を完全リセット(レップ一覧は保持)
                Object.assign(fs, { state: "idle", rep: null, hipBase: null, kneeWin: [], elbowWin: [], prevWrist: null, smooth: null, smoothW: null, bodyH2d: null, scaleW: null });
              } else if (fs.selCenter) {
                selIdx = nearest(fs.selCenter);
              } else {
                let best = 0, bh = -1;
                poses.forEach((lm, i) => { const h = Math.abs((lm[27].y + lm[28].y) / 2 - lm[0].y); if (h > bh) { bh = h; best = i; } });
                selIdx = best;
              }
              fs.selCenter = centers[selIdx];
            }
            const selPts = selIdx >= 0 ? processFrame(poses[selIdx], res.worldLandmarks?.[selIdx], tMs) : null;
            drawPoses(poses, selIdx, selPts);
          } catch { /* フレーム失敗は無視 */ }
        }
        if (useRVFC) vid.requestVideoFrameCallback(() => step());
        else rafRef.current = requestAnimationFrame(step);
      };
      step();
    } catch (e) {
      stopForm();
      setFormErr(source === "camera"
        ? "カメラを起動できませんでした。ブラウザのカメラ許可と、他アプリがカメラを使っていないかを確認してください。"
        : "解析エンジンまたは動画の読み込みに失敗しました。通信環境を確認してください。");
    }
  };

  // フォームラボを離れたら必ずカメラ・解析を停止
  useEffect(() => { if (mode !== "form") stopForm(); }, [mode]); // eslint-disable-line

  // 集計は平均でなく中央値(1本の誤検出に引きずられないロバスト統計)
  const median = arr => { const a = [...arr].sort((x, y) => x - y); const m = a.length >> 1; return a.length % 2 ? a[m] : (a[m - 1] + a[m]) / 2; };
  const repAvg = reps.length ? {
    score: median(reps.map(r => r.score)),
    hit: median(reps.map(r => r.maxWristH)),
    elbow: median(reps.map(r => r.elbowAtMax)),
    knee: median(reps.map(r => r.minKnee)),
    jump: median(reps.map(r => r.maxJump)),
    speed: median(reps.map(r => r.maxSpeed ?? 0)),
    cock: median(reps.map(r => r.minElbow ?? 150)),
    n: reps.length,
  } : null;

  // ★お手本リスト操作(同じ種目内でONは1つだけ=比較対象)
  const persistRefs = refs => { try { localStorage.setItem(FORM_REFS_KEY, JSON.stringify(refs)); } catch { /* noop */ } return refs; };
  const addFormRef = () => {
    if (!repAvg) return;
    const entry = {
      id: `ref-${Date.now()}`, label: `マイお手本 ${new Date().toLocaleDateString("ja-JP", { month: "numeric", day: "numeric" })}`,
      kind: formKind, hit: repAvg.hit, elbow: repAvg.elbow, knee: repAvg.knee, jump: repAvg.jump,
      speed: repAvg.speed, cock: repAvg.cock, // 振り速度・引き肘も保存(全項目比較用)
      n: repAvg.n, enabled: true, savedAt: new Date().toISOString(),
    };
    setFormRefs(rs => persistRefs([...rs.map(r => r.kind === formKind ? { ...r, enabled: false } : r), entry]));
  };
  const toggleFormRef = id => setFormRefs(rs => {
    const target = rs.find(r => r.id === id);
    if (!target) return rs;
    const turningOn = !target.enabled;
    return persistRefs(rs.map(r =>
      r.id === id ? { ...r, enabled: turningOn }
        : turningOn && r.kind === target.kind ? { ...r, enabled: false }
          : r
    ));
  });
  const deleteFormRef = id => setFormRefs(rs => persistRefs(rs.filter(r => r.id !== id)));
  const renameFormRef = (id, label) => setFormRefs(rs => persistRefs(rs.map(r => r.id === id ? { ...r, label } : r)));
  const restorePresets = () => setFormRefs(rs =>
    persistRefs([...rs, ...BUILTIN_REFS.filter(b => !rs.some(r => r.id === b.id)).map(b => ({ ...b, enabled: false }))])
  );
  const presetsMissing = BUILTIN_REFS.some(b => !formRefs.some(r => r.id === b.id));
  const activeRef = formRefs.find(r => r.enabled && r.kind === formKind);

  const jumpCmOf = j => heightCm ? ` (約${Math.round(j * +heightCm * 0.85)}cm)` : "";
  const deleteRep = t => setReps(rs => rs.filter(r => r.t !== t)); // 誤検出スイングの個別削除
  const remeasure = () => { if (lastFileRef.current) startForm("file", lastFileRef.current); };

  const genFormAdvice = async () => {
    if (!repAvg) return;
    setFormAdviceLoading(true);
    const fmt = a => `打点+${Math.round(a.hit * 100)}% / 肘${Math.round(a.elbow)}° / 膝${Math.round(a.knee)}° / ジャンプ${Math.round(a.jump * 100)}%`;
    const summary = `種目: ${formKind} / 本数: ${repAvg.n} / 平均スコア${Math.round(repAvg.score)}点 / 計測平均: ${fmt(repAvg)} / テイクバック肘${Math.round(repAvg.cock)}° / 振り速度${repAvg.speed.toFixed(1)}身長/秒${activeRef ? ` / お手本(${activeRef.label}): ${fmt(activeRef)}` : ""}`;
    const pts = await formCoachLLM(summary, apiKey);
    setFormAdvice(pts || buildFormTips(repAvg)); // API未接続でも計測値から毎回組み立てる
    setFormAdviceLoading(false);
  };
  const saveApiKey = v => { setApiKey(v); try { localStorage.setItem(API_KEY_KEY, v); } catch { /* noop */ } };

  const editName = (team, idx, name) => {
    setRoster(r => ({ ...r, [team]: r[team].map((p, i) => i === idx ? { ...p, name } : p) }));
  };
  // 対角チェック: P1-P4 / P2-P5 / P3-P6 が対角ペア(同ポジション、またはセッター⇔ライト)か
  const pairOk = (a, b) => a === b || (a === "セッター" && b === "ライト") || (a === "ライト" && b === "セッター");
  const diagonalOk = team => [0, 1, 2].every(i =>
    pairOk(roster[team][lineup[team][i]].pos, roster[team][lineup[team][i + 3]].pos)
  );

  // ===== レポート集計 =====
  const allSets = [...archived, ...(rallies.length ? [{ log, verdicts, us, them, winner: null, setNo }] : [])];
  const combinedLogs = allSets.map(s => s.log);
  const combinedRallies = combinedLogs.flat().filter(r => r.type === "rally");
  const calib = calibrateWeights(combinedLogs);
  const afterTO = allSets.flatMap(s =>
    s.log.map((r, i) => r.type === "timeout" && (r.team ?? "us") === "us" ? i : -1).filter(i => i >= 0).map(i => next3Outcome(s.log, i + 1))
  ).filter(Boolean);
  const ignoredOut = allSets.flatMap(s =>
    s.verdicts.filter(v => v.action === "ignored").map(v => next3Outcome(s.log, v.atIndex))
  ).filter(Boolean);
  const rateOf = arr => arr.length ? arr.reduce((s, o) => s + o.won, 0) / arr.reduce((s, o) => s + o.n, 0) : null;
  const toRate = rateOf(afterTO), igRate = rateOf(ignoredOut);
  const verdictsAll = allSets.flatMap(s => s.verdicts.map(v => ({ ...v, _log: s.log })));
  const alertVerdicts = verdictsAll.filter(v => v.alert);
  const correctAlerts = alertVerdicts.filter(v => {
    const o = next3Outcome(v._log, v.atIndex);
    return o && o.won <= 1;
  }).length;

  const lossByPlayer = {}; const winByPlayer = {};
  const lossByOppPos = { "レフト": 0, "センター": 0, "ライト": 0, "セッター": 0 };
  let aceByOpp = 0, ownErrCount = 0;
  const rotStats = Array.from({ length: 6 }, () => ({ won: 0, lost: 0 }));
  combinedRallies.forEach(r => {
    const key = tKey(r.target);
    if (r.e === -1) {
      lossByPlayer[key] = (lossByPlayer[key] || 0) + 1;
      if (r.play === "被サーブ") aceByOpp++;
      else if (r.play === "自滅エラー") ownErrCount++;
      else if (r.target.team === "them") {
        const pos = roster.them[r.target.idx]?.pos;
        if (pos in lossByOppPos) lossByOppPos[pos]++;
      }
    } else if (r.target.team === "us") {
      winByPlayer[key] = (winByPlayer[key] || 0) + 1;
    }
    if (typeof r.rotUs === "number") rotStats[r.rotUs][r.e === 1 ? "won" : "lost"]++;
  });
  const keyToTarget = k => { const [team, idx] = k.split("-"); return { team, idx: +idx }; };
  const topLoss = Object.entries(lossByPlayer).sort((a, b) => b[1] - a[1]).slice(0, 4);
  const topWin = Object.entries(winByPlayer).sort((a, b) => b[1] - a[1]).slice(0, 3);
  const lossByPlay = {};
  combinedRallies.filter(r => r.e === -1).forEach(r => { lossByPlay[r.play] = (lossByPlay[r.play] || 0) + 1; });
  const topLossPlay = Object.entries(lossByPlay).sort((a, b) => b[1] - a[1]);
  const worstRot = rotStats.map((s, i) => ({ i, ...s, diff: s.won - s.lost })).filter(s => s.won + s.lost >= 3).sort((a, b) => a.diff - b.diff)[0];

  // ★試合中の「鬼門ローテ」事前警告(今日のデータからこのローテが弱いと検知したら入った瞬間に知らせる)
  const curRot = rot.us % 6;
  const curRotStat = rotStats[curRot];
  const weakRotNow = mode === "game" && curRotStat.won + curRotStat.lost >= 3 && curRotStat.lost - curRotStat.won >= 2;

  // ★ターニングポイント抽出(勝率の変動が大きかったラリー Top3)
  const turningPoints = allSets.flatMap((s, si) =>
    s.log.filter(r => r.type === "rally" && typeof r.wp === "number" && typeof r.wpBefore === "number")
      .map((r, _, arr) => ({ r, si, d: Math.abs(r.wp - r.wpBefore), idxInSet: s.log.indexOf(r) }))
  ).sort((a, b) => b.d - a.d).slice(0, 3);

  const genMenu = async () => {
    setMenuLoading(true);
    const stats = `失点内訳: ${topLossPlay.map(([k, v]) => `${k}${v}本`).join("、")} / 失点元(選手別): ${topLoss.map(([k, v]) => `${labelOf(keyToTarget(k))}${v}本`).join("、")}${worstRot ? ` / 弱いローテ: R${worstRot.i + 1}(${worstRot.won}得点${worstRot.lost}失点)` : ""} / セットカウント ${setsWon.us}-${setsWon.them}`;
    const result = await practiceMenu(stats, apiKey);
    setMenu(result || FALLBACK_MENU);
    setMenuLoading(false);
  };

  const genStory = async () => {
    setStoryLoading(true);
    const tp = turningPoints.map(t => {
      const before = Math.round(t.r.wpBefore * 100), after = Math.round(t.r.wp * 100);
      return `SET${allSets[t.si].setNo || t.si + 1}で${labelOf(t.r.target)}の${t.r.play}(勝率${before}%→${after}%)`;
    }).join("、");
    const summary = `セットカウント自${setsWon.us}-${setsWon.them}相手 / セットスコア: ${allSets.map(s => `${s.us}-${s.them}`).join(", ")} / 得点源: ${topWin.map(([k, v]) => `${labelOf(keyToTarget(k))}${v}点`).join("、")} / ターニングポイント: ${tp || "なし"} / タイムアウト${afterTO.length}回実施`;
    const result = await matchStory(summary, apiKey);
    setStory(result || { headline: "熱戦の記録", story: `セットカウント${setsWon.us}-${setsWon.them}。${topWin.length ? labelOf(keyToTarget(topWin[0][0])) + "がチームを牽引した。" : ""}データは次の勝利への足がかりだ。` });
    setStoryLoading(false);
  };

  // ★シェア画像: 試合サマリーを1枚のカード画像(PNG)に描いてダウンロード
  const exportShareImage = () => {
    const cv = document.createElement("canvas"); cv.width = 1080; cv.height = 1350;
    const x = cv.getContext("2d");
    const rr = (px, py, w, h, r) => { x.beginPath(); x.moveTo(px + r, py); x.arcTo(px + w, py, px + w, py + h, r); x.arcTo(px + w, py + h, px, py + h, r); x.arcTo(px, py + h, px, py, r); x.arcTo(px, py, px + w, py, r); x.closePath(); };
    const F = (w, s) => `${w} ${s}px 'M PLUS Rounded 1c', sans-serif`;
    // 背景グラデ
    const g = x.createLinearGradient(0, 0, 0, 1350); g.addColorStop(0, "#4C84FF"); g.addColorStop(1, "#6C5CE7");
    x.fillStyle = g; x.fillRect(0, 0, 1080, 1350);
    // ヘッダー
    x.fillStyle = "rgba(255,255,255,.85)"; x.font = F(800, 30); x.textAlign = "center";
    x.fillText("🏐 MOMENTUM COACH", 540, 88);
    x.fillStyle = "#fff"; x.font = F(900, 52);
    const title = (matchTitle.trim() || `${teamName}の試合`).slice(0, 16);
    x.fillText(title, 540, 168);
    x.fillStyle = "rgba(255,255,255,.75)"; x.font = F(700, 26);
    x.fillText(new Date().toLocaleDateString("ja-JP", { year: "numeric", month: "long", day: "numeric" }), 540, 212);
    // 白カード
    x.fillStyle = "#FFFFFF"; rr(60, 250, 960, 1010, 36); x.fill();
    // セットカウント
    x.fillStyle = "#7E8AA6"; x.font = F(800, 26); x.fillText("セットカウント", 540, 320);
    x.font = F(900, 120);
    x.fillStyle = "#4C84FF"; x.textAlign = "right"; x.fillText(String(setsWon.us), 470, 440);
    x.fillStyle = "#B7C0D2"; x.textAlign = "center"; x.fillText("-", 540, 436);
    x.fillStyle = "#FF6B6B"; x.textAlign = "left"; x.fillText(String(setsWon.them), 610, 440);
    x.textAlign = "center"; x.fillStyle = "#7E8AA6"; x.font = F(700, 28);
    x.fillText(allSets.map(s => `${s.us}-${s.them}`).join("  /  "), 540, 500);
    // モメンタム曲線(最終セット)
    const lastSet = allSets[allSets.length - 1];
    if (lastSet) {
      const ser = momentumSeries(lastSet.log, toF); const n = ser.length;
      x.fillStyle = "#7E8AA6"; x.font = F(800, 24); x.fillText("流れ(モメンタム)の推移", 540, 570);
      x.fillStyle = "#EEF2FA"; rr(120, 592, 840, 190, 20); x.fill();
      x.strokeStyle = "#E0E6F2"; x.beginPath(); x.moveTo(140, 687); x.lineTo(940, 687); x.stroke();
      x.strokeStyle = "#4C84FF"; x.lineWidth = 5; x.lineJoin = "round"; x.beginPath();
      ser.forEach((v, i) => { const px = 140 + (n > 1 ? i / (n - 1) : 0) * 800; const py = 687 - Math.max(-5, Math.min(5, v)) / 5 * 80; i ? x.lineTo(px, py) : x.moveTo(px, py); });
      x.stroke(); x.lineWidth = 1;
    }
    // MVP & ターニングポイント
    let yy = 850;
    x.fillStyle = "#EEF2FA"; rr(120, yy - 40, 840, 84, 20); x.fill();
    x.fillStyle = "#1B2440"; x.font = F(800, 30);
    const mvp = topWin.length ? `⭐ MVP: ${labelOf(keyToTarget(topWin[0][0]))}(${topWin[0][1]}得点)` : "⭐ 全員で掴んだ試合";
    x.fillText(mvp.slice(0, 26), 540, yy + 14); yy += 116;
    if (turningPoints.length) {
      const t = turningPoints[0];
      x.fillStyle = "#EEF2FA"; rr(120, yy - 40, 840, 84, 20); x.fill();
      x.fillStyle = "#1B2440"; x.font = F(800, 28);
      x.fillText(`⚡ 分岐点: ${t.r.play}(${labelOf(t.r.target)}) 勝率${Math.round(t.r.wpBefore * 100)}%→${Math.round(t.r.wp * 100)}%`.slice(0, 32), 540, yy + 12); yy += 116;
    }
    // 名場面
    const hl = detectHighlights(allSets).slice(0, 3);
    hl.forEach(h => {
      x.fillStyle = "#FFF6E6"; rr(120, yy - 40, 840, 78, 20); x.fill();
      x.fillStyle = "#C57F12"; x.font = F(800, 28);
      x.fillText(`${h.e} ${h.t}(${h.d})`, 540, yy + 10); yy += 104;
    });
    // フッター
    x.fillStyle = "rgba(255,255,255,.85)"; x.font = F(700, 24);
    x.fillText("Momentum Coach — 試合の流れを見える化", 540, 1320);
    const a = document.createElement("a");
    a.href = cv.toDataURL("image/png");
    a.download = `match_${Date.now()}.png`;
    a.click();
  };

  // ★研究用データエクスポート(JSON)
  const exportData = () => {
    const data = {
      exportedAt: new Date().toISOString(),
      model: { alpha: ALPHA, weights: PLAYS, candidateThreshold: CANDIDATE_THRESHOLD },
      roster, lineup, setsWon,
      sets: allSets.map(s => ({ setNo: s.setNo, score: `${s.us}-${s.them}`, winner: s.winner, log: s.log, aiVerdicts: s.verdicts })),
    };
    const blob = new Blob([JSON.stringify(data, null, 2)], { type: "application/json" });
    const a = document.createElement("a");
    a.href = URL.createObjectURL(blob);
    a.download = `volleyball_match_${Date.now()}.json`;
    a.click();
  };

  const heat = Math.max(-1, Math.min(1, m / M_MAX));
  // 明るい・柔らかいテーマ。surf=ネスト面、ink/sub=文字色
  const C = { us: "#4C84FF", them: "#FF6B6B", warn: "#FF9F2E", warnText: "#C57F12", txt: "#1B2440", dim: "#7E8AA6", line: "#E7ECF5", ok: "#2FBF8F", surf: "#EEF2FA" };
  const auraColor = heat < 0 ? `rgba(255,107,107,${Math.min(.22, -heat * .26)})` : `rgba(76,132,255,${Math.min(.22, heat * .26)})`;
  const threatColor = threatPct < 45 ? C.ok : threatPct < 70 ? C.warn : C.them;
  const threatLabel = threatPct < 45 ? "平常" : threatPct < 70 ? "注視" : "危険";
  const panel = { background: "#FFFFFF", borderRadius: 24, padding: 16, border: `1px solid ${C.line}`, boxShadow: "0 8px 24px rgba(40,60,110,.07)" };
  const btn = (bg, extra = {}) => ({
    background: bg, color: "#fff", border: "none", borderRadius: 18,
    fontFamily: "'M PLUS Rounded 1c', sans-serif", fontWeight: 800, cursor: "pointer",
    padding: "20px 8px", fontSize: 18, width: "100%", transition: "transform .08s", ...extra,
  });
  const press = e => { e.currentTarget.style.transform = "scale(.93)"; };
  const release = e => { e.currentTarget.style.transform = "scale(1)"; };
  const ringR = 84, ringC = 2 * Math.PI * ringR;
  const posColor = pos => pos === "レフト" ? "#FF8C42" : pos === "ライト" ? "#B66EFF" : pos === "セッター" ? "#46d68c" : "#4DD0E1";

  // セット別チャート(モメンタム+勝率の2本立て)
  const chartW = 320, chartH = 110, padX = 12;
  const SetChart = ({ s, label }) => {
    const ser = momentumSeries(s.log, toF);
    const n = ser.length;
    const px = i => padX + (n > 1 ? (i / (n - 1)) * (chartW - padX * 2) : 0);
    const py = v => chartH / 2 - (Math.max(M_MIN, Math.min(M_MAX, v)) / M_MAX) * (chartH / 2 - 12);
    const pyW = w => chartH - 12 - w * (chartH - 24); // 勝率0-1
    const d = ser.map((v, i) => `${i ? "L" : "M"}${px(i).toFixed(1)},${py(v).toFixed(1)}`).join(" ");
    // 勝率曲線(記録済みのwpスナップショットから)
    const wpPts = [{ x: px(0), y: pyW(0.5) }];
    s.log.forEach((r, i) => { if (r.type === "rally" && typeof r.wp === "number") wpPts.push({ x: px(i + 1), y: pyW(r.wp) }); });
    const dW = wpPts.map((p, i) => `${i ? "L" : "M"}${p.x.toFixed(1)},${p.y.toFixed(1)}`).join(" ");
    const tos = s.log.map((r, i) => r.type === "timeout" ? { i, team: r.team ?? "us" } : null).filter(Boolean);
    return (
      <div style={{ marginBottom: 10 }}>
        <div style={{ fontSize: 11, fontWeight: 800, marginBottom: 2, color: s.winner === "us" ? C.us : s.winner === "them" ? C.them : C.dim }}>
          {label} {s.us}-{s.them} {s.winner === "us" ? "○獲得" : s.winner === "them" ? "●失う" : "(進行中)"}
        </div>
        <svg viewBox={`0 0 ${chartW} ${chartH}`} style={{ width: "100%" }}>
          <line x1={padX} y1={chartH / 2} x2={chartW - padX} y2={chartH / 2} stroke={C.line} strokeDasharray="3 3" />
          <path d={dW} fill="none" stroke={C.warn} strokeWidth="1.5" opacity=".8" strokeDasharray="4 3" />
          <path d={d} fill="none" stroke={C.us} strokeWidth="2.5" strokeLinejoin="round" />
          {tos.map(({ i: idx, team }, i) => (
            <g key={i}>
              <circle cx={px(idx + 1)} cy={py(ser[idx + 1])} r="6" fill={team === "them" ? C.them : C.warn} />
              <text x={px(idx + 1)} y={py(ser[idx + 1]) + 3} textAnchor="middle" fontSize="7" fontWeight="bold" fill={team === "them" ? "#fff" : "#1a1a1a"}>T</text>
            </g>
          ))}
          {(s.verdicts || []).filter(v => v.action === "ignored").map((v, i) => (
            <circle key={i} cx={px(v.atIndex)} cy={py(ser[v.atIndex] ?? 0)} r="5" fill="none" stroke={C.them} strokeWidth="2" />
          ))}
        </svg>
      </div>
    );
  };

  // ★コート・ヒートマップ: 相手のどこから失点しているか
  const CourtHeatmap = () => {
    const max = Math.max(1, ...Object.values(lossByOppPos), aceByOpp, ownErrCount);
    const zone = (cx, cy, count, lbl, color) => {
      const r = 10 + (count / max) * 22;
      return (
        <g>
          <circle cx={cx} cy={cy} r={r} fill={color} opacity={count ? 0.25 + (count / max) * 0.55 : 0.08} />
          <text x={cx} y={cy - 2} textAnchor="middle" fontSize="10" fontWeight="900" fill="#fff">{count}</text>
          <text x={cx} y={cy + 10} textAnchor="middle" fontSize="7" fill="#cfd8ec">{lbl}</text>
        </g>
      );
    };
    // 相手コートは対面: 相手のレフトはこちらから見て右側
    return (
      <svg viewBox="0 0 320 190" style={{ width: "100%" }}>
        <rect x="20" y="10" width="280" height="80" rx="4" fill="#1c2742" stroke={C.line} />
        <rect x="20" y="100" width="280" height="80" rx="4" fill="#141d33" stroke={C.line} />
        <line x1="20" y1="95" x2="300" y2="95" stroke="#fff" strokeWidth="3" opacity=".7" />
        <text x="160" y="98" textAnchor="middle" fontSize="8" fill="#fff" opacity=".9">━ ネット ━</text>
        <text x="28" y="22" fontSize="8" fill={C.them} fontWeight="900">相手コート(攻撃の出どころ)</text>
        <text x="28" y="172" fontSize="8" fill={C.us} fontWeight="900">自コート</text>
        {zone(250, 55, lossByOppPos["レフト"], "相手レフト", C.them)}
        {zone(160, 55, lossByOppPos["センター"], "相手センター", C.them)}
        {zone(70, 55, lossByOppPos["ライト"] + lossByOppPos["セッター"], "相手ライト", C.them)}
        {zone(160, 24, aceByOpp, "サーブ", "#B66EFF")}
        {zone(160, 140, ownErrCount, "自滅エラー", C.warn)}
      </svg>
    );
  };

  const CourtSelect = ({ team, onPick, pickSlot }) => {
    const slots = [[4, 3, 2], [5, 6, 1]];
    const serving = rot.serving === team;
    return (
      <div>
        <div style={{ textAlign: "center", fontSize: 10, color: C.dim, fontWeight: 800, letterSpacing: 4, marginBottom: 6 }}>━━ ネット ━━</div>
        {slots.map((row, ri) => (
          <div key={ri} style={{ display: "grid", gridTemplateColumns: "1fr 1fr 1fr", gap: 8, marginBottom: 8 }}>
            {row.map(slot => {
              const idx = courtIdx(team, slot);
              const lib = liberoAt(team, slot);
              const p = lib ? { pos: "リベロ", name: lib.name } : roster[team][idx];
              const isServer = slot === 1 && serving;
              const pickable = !pickSlot || liberoCanStand(team, slot); // リベロ割当時は後衛(P1/P5/P6。P1は相手サーブ時)のみ選択可
              return (
                <button key={slot} disabled={!pickable}
                  style={btn(lib ? "linear-gradient(160deg, #6a4a1e, #4a3414)" : team === "us" ? "linear-gradient(160deg, #2a3f6e, #1e2d50)" : "linear-gradient(160deg, #5e2a33, #45202a)", {
                    padding: "12px 4px", fontSize: 14, opacity: pickable ? 1 : 0.35,
                    border: isServer ? `2px solid ${C.warn}` : (pickSlot && pickable) ? `2px dashed ${C.warn}` : lib ? `2px solid ${C.warn}99` : "2px solid transparent",
                  })}
                  onPointerDown={press} onPointerUp={release} onPointerLeave={release}
                  onClick={() => onPick(team, idx, lib?.name, slot)}>
                  <span style={{ fontSize: 9, fontWeight: 900, color: C.dim }}>P{slot}{isServer ? " 🏐" : lib ? " 🦺" : ""}</span><br />
                  <span style={{ fontSize: 9, fontWeight: 900, color: lib ? C.warn : posColor(p.pos) }}>{p.pos}</span><br />
                  <span style={{ fontSize: 14 }}>{pName(p)}</span>
                </button>
              );
            })}
          </div>
        ))}
        <div style={{ textAlign: "center", fontSize: 9, color: C.dim }}>{pickSlot ? "後衛(P5/P6、相手サーブ時はP1も)の選手をタップ" : "上段=前衛 / 下段=後衛(P1=サーバー)"}</div>
      </div>
    );
  };

  // ★コート型ローテーション設定(カード2枚タップで入れ替え)
  // ※コンポーネントではなく関数呼び出しでレンダリングする(毎レンダー再マウントによる入力フォーカス切れ防止)
  const renderCourtSetup = (team) => {
    const isUs = team === "us";
    const rows = [[4, 3, 2], [5, 6, 1]];
    const swap = (i, j) => setLineup(l => {
      const a = [...l[team]]; [a[i], a[j]] = [a[j], a[i]];
      return { ...l, [team]: a };
    });
    return (
      <div style={panel}>
        <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center", marginBottom: 10 }}>
          <span style={{ fontSize: 13, fontWeight: 900, color: isUs ? C.us : C.them }}>
            {isUs ? "🔵 自チームの配置" : "🔴 相手チームの配置"}
          </span>
          <span style={{ fontSize: 10, fontWeight: 900, padding: "3px 10px", borderRadius: 8, background: diagonalOk(team) ? "rgba(70,214,140,.15)" : "rgba(255,200,61,.15)", color: diagonalOk(team) ? C.ok : C.warn }}>
            {diagonalOk(team) ? "✓ 対角OK" : "⚠ 対角が崩れています"}
          </span>
        </div>
        <div style={{ textAlign: "center", fontSize: 10, color: C.dim, fontWeight: 800, letterSpacing: 3, marginBottom: 8 }}>━━ ネット側(前衛) ━━</div>
        {rows.map((row, ri) => (
          <div key={ri} style={{ display: "grid", gridTemplateColumns: "1fr 1fr 1fr", gap: 8, marginBottom: 8 }}>
            {row.map(slot => {
              const i = slot - 1, idx = lineup[team][i], p = roster[team][idx];
              const isServer = slot === 1 && firstServe === team;
              const isSel = selSlot && selSlot.team === team && selSlot.i === i;
              return (
                <button key={slot}
                  onClick={() => {
                    if (!selSlot || selSlot.team !== team) setSelSlot({ team, i });
                    else if (selSlot.i === i) setSelSlot(null);
                    else { swap(selSlot.i, i); setSelSlot(null); }
                  }}
                  style={btn(isUs ? "linear-gradient(160deg, #2a3f6e, #1e2d50)" : "linear-gradient(160deg, #5e2a33, #45202a)", {
                    padding: "16px 4px", position: "relative",
                    border: isSel ? `2px dashed ${C.warn}` : isServer ? `2px solid ${C.warn}` : "2px solid transparent",
                    boxShadow: isSel ? `0 0 16px ${C.warn}55` : "none",
                  })}>
                  {isServer && <span style={{ position: "absolute", top: 6, right: 8, fontSize: 14 }}>🏐</span>}
                  <span style={{ fontSize: 10, fontWeight: 900, color: C.dim, letterSpacing: 1 }}>P{slot}</span><br />
                  <span style={{ fontSize: 11, fontWeight: 900, color: posColor(p.pos) }}>{p.pos}{p.no ? ` ・#${p.no}` : ""}</span><br />
                  <span style={{ fontSize: 16, fontWeight: 900 }}>{p.name}</span>
                </button>
              );
            })}
          </div>
        ))}
        <div style={{ fontSize: 10, color: C.dim, marginBottom: 6 }}>
          {selSlot?.team === team ? "👆 入れ替え先のカードをタップ" : "カードを2枚タップで入れ替え、または下のボタンでローテを回す"}
        </div>
        {/* ★ローテを回す: 全員を1つずつ回転(P2→P1…P1→P6)。対角は保たれる */}
        <div style={{ display: "flex", gap: 8, marginBottom: 8 }}>
          <button onClick={() => { setSelSlot(null); setLineup(l => { const a = l[team]; return { ...l, [team]: [a[5], a[0], a[1], a[2], a[3], a[4]] }; }); }}
            style={{ flex: 1, background: C.surf, border: `1px solid ${C.line}`, color: C.txt, borderRadius: 10, padding: "9px 6px", cursor: "pointer", fontWeight: 800, fontSize: 12 }}>↩ 逆に回す</button>
          <button onClick={() => { setSelSlot(null); setLineup(l => { const a = l[team]; return { ...l, [team]: [a[1], a[2], a[3], a[4], a[5], a[0]] }; }); }}
            style={{ flex: 1, background: `${(isUs ? C.us : C.them)}15`, border: `1px solid ${(isUs ? C.us : C.them)}55`, color: isUs ? C.us : C.them, borderRadius: 10, padding: "9px 6px", cursor: "pointer", fontWeight: 800, fontSize: 12 }}>🔄 ローテを1つ回す</button>
        </div>
        {/* ★名簿エディタ(常時表示): 背番号 + 名前 */}
        <div style={{ paddingTop: 8, borderTop: `1px dashed ${C.line}` }}>
          <div style={{ fontSize: 11, fontWeight: 900, color: isUs ? C.us : C.them, marginBottom: 6 }}>📋 名簿({isUs ? "自" : "相手"}チーム・先発6人)</div>
          {lineup[team].map((rosterIdx, i) => {
            const p = roster[team][rosterIdx];
            return (
              <div key={i} style={{ display: "flex", alignItems: "center", gap: 6, marginBottom: 6 }}>
                <span style={{ fontFamily: "'Baloo 2'", fontWeight: 700, fontSize: 13, width: 24, color: i === 0 ? C.warn : C.dim }}>P{i + 1}</span>
                <span style={{ fontSize: 10, fontWeight: 900, padding: "5px 0", borderRadius: 8, width: 52, textAlign: "center", background: `${posColor(p.pos)}22`, color: posColor(p.pos), border: `1px solid ${posColor(p.pos)}55` }}>{p.pos}</span>
                <input value={p.no || ""} inputMode="numeric" onChange={e => setRoster(r => ({ ...r, [team]: r[team].map((x, k) => k === rosterIdx ? { ...x, no: e.target.value.replace(/[^0-9]/g, "").slice(0, 2) } : x) }))} maxLength={2} placeholder="#"
                  style={{ width: 42, textAlign: "center", background: "#EEF2FA", border: `1px solid ${C.line}`, borderRadius: 10, color: C.txt, padding: "9px 4px", fontSize: 13, fontWeight: 800, fontFamily: "'Baloo 2'", outline: "none" }} />
                <input value={p.name} onChange={e => editName(team, rosterIdx, e.target.value)} maxLength={10} placeholder={isUs ? "名前" : "名前(任意)"}
                  style={{ flex: 1, minWidth: 0, background: "#EEF2FA", border: `1px solid ${C.line}`, borderRadius: 10, color: C.txt, padding: "9px 10px", fontSize: 13, fontWeight: 700, fontFamily: "'M PLUS Rounded 1c', sans-serif", outline: "none" }} />
              </div>
            );
          })}
          {!isUs && <div style={{ fontSize: 10, color: C.dim, marginTop: 2 }}>相手は背番号だけでOK(名前は任意)。</div>}
          {isUs && (<>
            <div style={{ display: "flex", gap: 8, marginTop: 4 }}>
              <button onClick={() => { saveRoster(); setRosterMsg({ ok: true, t: "✓ この名簿を保存しました(次回も呼び出せます)" }); }}
                style={{ flex: 1, background: `${C.us}15`, border: `1px solid ${C.us}55`, color: C.us, borderRadius: 10, padding: "8px 6px", cursor: "pointer", fontWeight: 800, fontSize: 11 }}>💾 この名簿を保存</button>
              <button onClick={() => {
                const s = loadSavedRoster();
                const arr = Array.isArray(s?.us) ? s.us : null;
                if (arr && arr.length) {
                  // 6人に満たなければ既定で補完、多ければ先頭6人
                  const base = defaultRoster().us;
                  const us6 = Array.from({ length: 6 }, (_, i) => {
                    const p = arr[i];
                    return p ? { pos: p.pos || base[i].pos, name: p.name || "", no: p.no || "" } : { ...base[i] };
                  });
                  setRoster(r => ({ ...r, us: us6 }));
                  if (Array.isArray(s.lineup) && s.lineup.length === 6) setLineup(l => ({ ...l, us: s.lineup.slice(0, 6) }));
                  setBench(b => ({ ...b, us: Array.isArray(s.bench) ? s.bench.map(p => ({ name: p.name || "", no: p.no || "" })) : [] }));
                  setRosterMsg({ ok: true, t: "✓ 保存した名簿を呼び出しました" });
                } else {
                  setRosterMsg({ ok: false, t: "保存された名簿がありません。先に「💾 この名簿を保存」を押してください" });
                }
              }}
                style={{ flex: 1, background: "none", border: `1px solid ${C.line}`, color: C.dim, borderRadius: 10, padding: "8px 6px", cursor: "pointer", fontWeight: 800, fontSize: 11 }}>📂 保存名簿を呼び出し</button>
            </div>
            {rosterMsg && <div style={{ fontSize: 11, fontWeight: 800, marginTop: 6, color: rosterMsg.ok ? C.ok : C.warn }}>{rosterMsg.t}</div>}
          </>)}
        </div>
        {/* ★控え・リベロ登録(任意)は折りたたみ。先発だけ置きたい時はスクロール不要に */}
        <button onClick={() => setShowExtras(s => ({ ...s, [team]: !s[team] }))}
          style={{ marginTop: 10, width: "100%", background: "none", border: `1px dashed ${C.line}`, color: C.dim, borderRadius: 10, padding: "9px 6px", cursor: "pointer", fontWeight: 800, fontSize: 11 }}>
          {showExtras[team] ? "▲ 控え・リベロ登録を閉じる" : `▼ 控え・リベロを登録(任意)${(bench[team].filter(b => b.name?.trim()).length || liberos[team].length) ? ` ・登録済` : ""}`}
        </button>
        {showExtras[team] && (<>
        {/* ★控え選手(ベンチ)登録: 交代時に一覧から選べる */}
        <div style={{ marginTop: 10, paddingTop: 8, borderTop: `1px dashed ${C.line}` }}>
          <div style={{ display: "flex", alignItems: "center", justifyContent: "space-between", marginBottom: 6 }}>
            <span style={{ fontSize: 11, fontWeight: 900, color: "#7B5BE0" }}>🔄 控え選手(交代候補)</span>
            <button onClick={() => setBench(b => ({ ...b, [team]: [...b[team], { name: "", no: "" }] }))}
              style={{ background: "none", border: "1px solid #B66EFF66", color: "#7B5BE0", borderRadius: 8, padding: "4px 10px", cursor: "pointer", fontWeight: 800, fontSize: 11 }}>＋ 追加</button>
          </div>
          {bench[team].length === 0 ? (
            <div style={{ fontSize: 10, color: C.dim }}>控えを登録すると、試合中の交代で一覧から選べます(任意)。</div>
          ) : bench[team].map((b, bi) => (
            <div key={bi} style={{ display: "flex", alignItems: "center", gap: 6, marginBottom: 6 }}>
              <span style={{ fontSize: 10, fontWeight: 900, padding: "5px 0", borderRadius: 8, width: 52, textAlign: "center", background: "#B66EFF22", color: "#7B5BE0", border: "1px solid #B66EFF55" }}>控え</span>
              <input value={b.no || ""} inputMode="numeric" onChange={e => setBench(B => ({ ...B, [team]: B[team].map((x, k) => k === bi ? { ...x, no: e.target.value.replace(/[^0-9]/g, "").slice(0, 2) } : x) }))} maxLength={2} placeholder="#"
                style={{ width: 42, textAlign: "center", background: "#EEF2FA", border: `1px solid ${C.line}`, borderRadius: 10, color: C.txt, padding: "9px 4px", fontSize: 13, fontWeight: 800, fontFamily: "'Baloo 2'", outline: "none" }} />
              <input value={b.name} onChange={e => setBench(B => ({ ...B, [team]: B[team].map((x, k) => k === bi ? { ...x, name: e.target.value } : x) }))} maxLength={10} placeholder="名前"
                style={{ flex: 1, minWidth: 0, background: "#EEF2FA", border: `1px solid ${C.line}`, borderRadius: 10, color: C.txt, padding: "9px 10px", fontSize: 13, fontWeight: 700, fontFamily: "'M PLUS Rounded 1c', sans-serif", outline: "none" }} />
              <button onClick={() => setBench(B => ({ ...B, [team]: B[team].filter((_, k) => k !== bi) }))}
                style={{ background: "none", border: `1px solid ${C.line}`, color: C.dim, borderRadius: 8, padding: "7px 9px", cursor: "pointer", fontWeight: 800, fontSize: 12 }}>✕</button>
            </div>
          ))}
        </div>
        {/* ★リベロ登録(最大2名)。コート6人には含めず、試合中にP5/P6の後衛守備をオーバーレイ表示する */}
        <div style={{ marginTop: 10, paddingTop: 10, borderTop: `1px dashed ${C.line}` }}>
          <div style={{ display: "flex", alignItems: "center", justifyContent: "space-between", marginBottom: 6 }}>
            <span style={{ fontSize: 11, fontWeight: 900, color: C.warn }}>🦺 リベロ登録(最大2名)</span>
            {liberos[team].length < 2 && (
              <button onClick={() => setLiberos(L => ({ ...L, [team]: [...L[team], { name: "" }] }))}
                style={{ background: "none", border: `1px solid ${C.warn}66`, color: C.warnText, borderRadius: 8, padding: "4px 10px", cursor: "pointer", fontWeight: 800, fontSize: 11 }}>＋ 追加</button>
            )}
          </div>
          {liberos[team].length === 0 ? (
            <div style={{ fontSize: 10, color: C.dim }}>リベロを使う場合は登録してください(任意)。試合中に後衛守備へ出入りできます。</div>
          ) : liberos[team].map((L, li) => (
            <div key={li} style={{ display: "flex", alignItems: "center", gap: 6, marginBottom: 6 }}>
              <span style={{ fontSize: 10, fontWeight: 900, padding: "5px 0", borderRadius: 8, width: 56, textAlign: "center", background: `${C.warn}22`, color: C.warnText, border: `1px solid ${C.warn}55` }}>リベロ</span>
              <input value={L.name} onChange={e => setLiberos(Ls => ({ ...Ls, [team]: Ls[team].map((x, i) => i === li ? { name: e.target.value } : x) }))} maxLength={10} placeholder="名前"
                style={{ flex: 1, minWidth: 0, background: "#EEF2FA", border: `1px solid ${C.line}`, borderRadius: 10, color: C.txt, padding: "9px 10px", fontSize: 13, fontWeight: 700, fontFamily: "'M PLUS Rounded 1c', sans-serif", outline: "none" }} />
              <button onClick={() => setLiberos(Ls => ({ ...Ls, [team]: Ls[team].filter((_, i) => i !== li) }))}
                style={{ background: "none", border: `1px solid ${C.line}`, color: C.dim, borderRadius: 8, padding: "7px 9px", cursor: "pointer", fontWeight: 800, fontSize: 12 }}>✕</button>
            </div>
          ))}
        </div>
        </>)}
      </div>
    );
  };

  // ★ホーム画面の機能カード
  const HomeCard = ({ emoji, title, desc, accent, badge, onClick }) => (
    <button onClick={onClick} onPointerDown={press} onPointerUp={release} onPointerLeave={release}
      style={{
        ...panel, display: "flex", alignItems: "center", gap: 14, cursor: "pointer", textAlign: "left",
        width: "100%", color: C.txt, fontFamily: "'M PLUS Rounded 1c', sans-serif", transition: "transform .08s",
        border: `1px solid ${accent}44`, boxShadow: `0 4px 18px ${accent}22`,
      }}>
      <span style={{ fontSize: 30 }}>{emoji}</span>
      <span style={{ flex: 1 }}>
        <span style={{ display: "flex", alignItems: "center", gap: 8 }}>
          <span style={{ fontSize: 16, fontWeight: 900 }}>{title}</span>
          {badge && <span style={{ fontSize: 9, fontWeight: 900, padding: "2px 8px", borderRadius: 8, background: `${accent}22`, color: accent }}>{badge}</span>}
        </span>
        <span style={{ display: "block", fontSize: 11, color: C.dim, lineHeight: 1.7, marginTop: 4 }}>{desc}</span>
      </span>
      <span style={{ fontSize: 20, color: accent }}>›</span>
    </button>
  );

  return (
    <div style={{
      minHeight: "100vh", color: C.txt, fontFamily: "'M PLUS Rounded 1c', sans-serif",
      display: "flex", justifyContent: "center", position: "relative", overflow: "hidden",
      background: `radial-gradient(120% 90% at 50% -10%, ${auraColor}, transparent 55%), linear-gradient(180deg, #EEF3FC, #F6F8FD)`,
      transition: "background 1s", animation: shake ? "shake .45s" : "none",
    }}>
      <style>{`
        @import url('https://fonts.googleapis.com/css2?family=Baloo+2:wght@600;700;800&family=M+PLUS+Rounded+1c:wght@500;700;800;900&display=swap');
        @keyframes pop { 0%{transform:scale(1)} 35%{transform:scale(1.45) rotate(-4deg)} 100%{transform:scale(1)} }
        @keyframes pulse { 0%,100%{opacity:1} 50%{opacity:.45} }
        @keyframes shake { 0%,100%{transform:translateX(0)} 20%{transform:translateX(-8px)} 40%{transform:translateX(7px)} 60%{transform:translateX(-5px)} 80%{transform:translateX(3px)} }
        @keyframes flashIn { 0%{opacity:.85} 100%{opacity:0} }
        @keyframes rise { 0%{transform:translate(0,0) rotate(0); opacity:1} 100%{transform:translate(var(--dx), var(--dy)) rotate(var(--rot)); opacity:0} }
        @keyframes slideUp { 0%{transform:translateY(18px); opacity:0} 100%{transform:translateY(0); opacity:1} }
        @keyframes siren { 0%,100%{box-shadow:0 0 0 0 rgba(255,74,61,.8)} 50%{box-shadow:0 0 60px 14px rgba(255,74,61,.55)} }
        @keyframes rainFall { 0%{transform:translateY(-6vh)} 100%{transform:translateY(108vh)} }
        @keyframes lightning { 0%,88.5%,91.5%,100%{opacity:0} 89%{opacity:.45} 90%{opacity:.06} 90.7%{opacity:.3} }
        @keyframes floatBall { 0%,100%{transform:translateY(0)} 50%{transform:translateY(-3px)} }
        @keyframes marquee { 0%{background-position:0 0} 100%{background-position:56px 0} }
        @keyframes comboPop { 0%{transform:scale(.4) rotate(-8deg); opacity:0} 60%{transform:scale(1.2) rotate(3deg)} 100%{transform:scale(1)} }
        @keyframes zoomIn { 0%{transform:scale(.6); opacity:0} 100%{transform:scale(1); opacity:1} }
        input::placeholder { color: #5a6685; }
      `}</style>

      {flash && (
        <div style={{ position: "fixed", inset: 0, zIndex: 40, pointerEvents: "none", background: flash === "win" ? "radial-gradient(circle, rgba(61,139,255,0) 30%, rgba(61,139,255,.9))" : "radial-gradient(circle, rgba(255,74,61,0) 30%, rgba(255,74,61,.9))", animation: "flashIn .6s ease-out forwards" }} />
      )}
      <div style={{ position: "fixed", inset: 0, zIndex: 65, pointerEvents: "none" }}>
        {particles.map(p => (
          <span key={p.id} style={{ position: "absolute", left: `${p.x}%`, top: "45%", fontSize: p.size, "--dx": `${p.dx}px`, "--dy": `${p.dy}px`, "--rot": `${p.rot}deg`, animation: `rise ${p.dur}s ease-out forwards` }}>{p.emoji}</span>
        ))}
      </div>

      <div style={{ width: "100%", maxWidth: 430, padding: "16px 16px 24px", display: "flex", flexDirection: "column", gap: 14, position: "relative", zIndex: 10 }}>

        {mode === "home" ? (<>
          {/* ============ ホーム画面(プロフィール+育成) ============ */}
          <div style={{ display: "flex", alignItems: "center", justifyContent: "center", gap: 8, marginTop: 6 }}>
            <span style={{ fontSize: 22 }}>🏐</span>
            <span style={{ fontFamily: "'Baloo 2'", fontSize: 18, fontWeight: 800, letterSpacing: 1, color: C.txt }}>MOMENTUM COACH{apiKey ? " AI" : ""}</span>
          </div>

          {/* プロフィール(レベル・EXP・連続日数) */}
          <div style={{ borderRadius: 24, padding: 16, color: "#fff", background: "linear-gradient(135deg, #4C84FF, #7B68EE)", boxShadow: "0 14px 30px rgba(76,99,230,.28)", display: "flex", gap: 14, alignItems: "center" }}>
            <div style={{ position: "relative", width: 62, height: 62, flexShrink: 0 }}>
              <div style={{ position: "absolute", inset: 0, borderRadius: "50%", background: `conic-gradient(#FFE36E ${Math.round(profile.into / profile.need * 100)}%, rgba(255,255,255,.28) 0)` }} />
              <div style={{ position: "absolute", inset: 5, borderRadius: "50%", background: "rgba(255,255,255,.18)", display: "flex", alignItems: "center", justifyContent: "center", fontSize: 26 }}>🏐</div>
              <div style={{ position: "absolute", bottom: -4, right: -4, fontSize: 10, fontWeight: 900, color: "#5A3B00", padding: "2px 7px", borderRadius: 999, background: "linear-gradient(135deg,#FFC83D,#FF9F2E)" }}>Lv.{profile.level}</div>
            </div>
            <div style={{ flex: 1, minWidth: 0 }}>
              <div style={{ display: "flex", alignItems: "center", gap: 8 }}>
                {editingName ? (
                  <input value={teamName} autoFocus onChange={e => setTeamName(e.target.value)} maxLength={12}
                    onBlur={() => { saveTeamName(teamName); setEditingName(false); }}
                    onKeyDown={e => { if (e.key === "Enter") { saveTeamName(teamName); setEditingName(false); } }}
                    style={{ flex: 1, minWidth: 0, background: "rgba(255,255,255,.12)", border: "1px solid rgba(255,255,255,.3)", borderRadius: 8, color: "#fff", padding: "4px 8px", fontSize: 15, fontWeight: 800, fontFamily: "'M PLUS Rounded 1c', sans-serif", outline: "none" }} />
                ) : (<>
                  <span style={{ fontSize: 16, fontWeight: 900 }}>{teamName}</span>
                  <button onClick={() => setEditingName(true)} aria-label="名前を変更" style={{ background: "none", border: "none", color: "rgba(255,255,255,.6)", cursor: "pointer", fontSize: 12, padding: 0 }}>✏</button>
                </>)}
                <span style={{ marginLeft: "auto", fontSize: 10, fontWeight: 900, padding: "2px 8px", borderRadius: 999, background: "rgba(255,107,107,.25)", color: "#FFC2C2", flexShrink: 0 }}>🔥 {dayStreak}日連続</span>
              </div>
              <div style={{ fontSize: 11, fontWeight: 700, opacity: .9, margin: "6px 0 4px" }}>
                あと <b style={{ color: "#FFE36E" }}>{profile.need - profile.into} EXP</b> でLv.{profile.level + 1}
              </div>
              <div style={{ height: 8, borderRadius: 6, background: "rgba(255,255,255,.22)", overflow: "hidden" }}>
                <div style={{ height: "100%", width: `${Math.round(profile.into / profile.need * 100)}%`, background: "linear-gradient(90deg,#FFE36E,#FFC83D)", borderRadius: 6, transition: "width .5s" }} />
              </div>
            </div>
          </div>

          {/* 統計(すべて実データ) */}
          <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr 1fr", gap: 8 }}>
            {[["試合数", profile.own, C.us], ["観戦", profile.pro, "#B66EFF"], ["総ラリー", profile.ralliesN, C.ok]].map(([lbl, v, col]) => (
              <div key={lbl} style={{ ...panel, padding: "12px 6px", textAlign: "center" }}>
                <div style={{ fontFamily: "'Baloo 2'", fontSize: 22, color: col }}>{v}</div>
                <div style={{ fontSize: 10, color: C.dim, fontWeight: 700 }}>{lbl}</div>
              </div>
            ))}
          </div>

          {/* 実績バッジ */}
          <div style={panel}>
            <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center", marginBottom: 10 }}>
              <span style={{ fontSize: 13, fontWeight: 900, color: C.txt }}>🏅 実績バッジ</span>
              <span style={{ fontSize: 11, color: C.dim, fontWeight: 800 }}>{profile.got}/{profile.badges.length}</span>
            </div>
            <div style={{ display: "grid", gridTemplateColumns: "repeat(3, 1fr)", gap: 8 }}>
              {profile.badges.map(b => (
                <div key={b.id} style={{ textAlign: "center", padding: "8px 4px", borderRadius: 14, background: b.got ? "#FFF6E6" : C.surf, opacity: b.got ? 1 : .55 }}>
                  <div style={{ fontSize: 22, filter: b.got ? "none" : "grayscale(1)" }}>{b.icon}</div>
                  <div style={{ fontSize: 9, fontWeight: 800, color: b.got ? C.warnText : C.dim, marginTop: 2 }}>{b.label}</div>
                </div>
              ))}
            </div>
          </div>

          <HomeCard emoji="🏐" title="試合モード" accent={C.us} badge="⏱ タイムアウト提案つき"
            desc="試合をリアルタイム記録。流れと勝率を表示し、タイムアウトの取り時を知らせる。連続失点の危険度も表示。"
            onClick={() => { setMatchKind("match"); setSelSlot(null); setMode("setup"); }} />
          <HomeCard emoji="📺" title="観戦・学習モード" accent="#B66EFF"
            desc="プロや春高の試合を動画・観戦しながら記録。データは自動で学習センターに貯まり、分析に使える。"
            onClick={() => { setMatchKind("scout"); setSelSlot(null); setMode("setup"); }} />
          {/* ▼ AIフォームラボ: 一旦停止(試合分析・リアルタイム提案に集中)。復活時はこのカードのコメントを外すだけ。エンジン/画面コードは下部に温存。
          <HomeCard emoji="🎥" title="AIフォームラボ" accent={C.warn}
            badge="リアルタイム映像AI"
            desc="カメラ・動画から骨格を端末内でリアルタイム解析。スパイク/サーブを自動検出して採点し、プロのお手本と比較。"
            onClick={() => setMode("form")} />
          */}
          <HomeCard emoji="🧠" title="学習センター" accent={C.ok}
            badge={learnEntries.length ? `${learnEntries.length}試合` : null}
            desc="蓄積データからサイドアウト率・プレー重み・TO効果・サーブ順の強さを集計。"
            onClick={() => setMode("learn")} />

          <div style={{ fontSize: 10, color: C.dim, textAlign: "center", lineHeight: 1.8 }}>
            卒業研究プロトタイプ — モメンタム理論に基づくタイムアウト判定支援
          </div>
        </>) : mode === "learn" ? (<>
          {/* ============ AI学習センター ============ */}
          <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center" }}>
            <div style={{ fontWeight: 900, fontSize: 18 }}>🧠 学習センター</div>
            <button style={{ background: "none", border: `1px solid ${C.line}`, color: C.dim, borderRadius: 10, padding: "6px 14px", cursor: "pointer", fontWeight: 700, fontSize: 12 }} onClick={() => setMode("home")}>← ホーム</button>
          </div>
          <div style={{ fontSize: 12, color: C.dim, lineHeight: 1.7 }}>
            観戦・学習モードで記録した試合や、インポートしたプロ・春高の試合データを集計します。学習結果はTO判定・勝率予測・モメンタム計算に自動で反映されます。
          </div>

          <div style={panel}>
            <div style={{ fontSize: 12, color: C.dim, fontWeight: 800, marginBottom: 10 }}>📚 学習データ</div>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr 1fr", gap: 8, textAlign: "center" }}>
              {[
                ["自チーム試合", learnEntries.filter(e => e.source === "own").length, C.us],
                ["観戦・外部", learnEntries.filter(e => e.source === "pro").length, "#B66EFF"],
                ["総ラリー", learned?.ralliesN ?? 0, C.warn],
              ].map(([lbl, v, col]) => (
                <div key={lbl} style={{ background: "#EEF2FA", borderRadius: 12, padding: 10 }}>
                  <div style={{ fontFamily: "'Baloo 2'", fontSize: 24, color: col }}>{v}</div>
                  <div style={{ fontSize: 9, color: C.dim }}>{lbl}</div>
                </div>
              ))}
            </div>
            <button onClick={() => setLearnApply(v => !v)}
              style={btn(learnApply ? "linear-gradient(160deg, #1f5e40, #174530)" : "#232d47", { fontSize: 13, padding: "12px 8px", marginTop: 10, border: `1px solid ${learnApply ? C.ok : C.line}` })}>
              {learnApply ? "✓ 学習パラメータを適用中(タップでOFF)" : "学習パラメータの適用: OFF(タップでON)"}
            </button>
          </div>

          {learned ? (
            <div style={panel}>
              <div style={{ fontSize: 12, color: C.dim, fontWeight: 800, marginBottom: 10 }}>📐 学習済みパラメータ</div>
              <div style={{ fontSize: 13, lineHeight: 2.1 }}>
                <div>🎯 サーブ時得点率: <b style={{ color: C.warn }}>{learned.pServe !== null ? `${Math.round(learned.pServe * 100)}%` : "データ不足(30ラリー以上必要)"}</b>{learned.pServe !== null && <span style={{ fontSize: 10, color: C.dim }}> → 勝率予測に適用</span>}</div>
                <div>🛡 レシーブ時得点率: <b style={{ color: C.warn }}>{learned.pReceive !== null ? `${Math.round(learned.pReceive * 100)}%` : "—"}</b></div>
                <div>⏱ 自TO後3本の立て直し率: <b style={{ color: C.warn }}>{learned.toRate !== null ? `${Math.round(learned.toRate * 100)}%` : "データ不足"}</b>{learned.toRate !== null && <span style={{ fontSize: 10, color: C.dim }}> → 分断係数 {learned.toFactor.toFixed(2)}</span>}</div>
                <div>🛑 相手TO後の得点維持率: <b style={{ color: C.warn }}>{learned.toRateOpp !== null ? `${Math.round(learned.toRateOpp * 100)}%` : "データ不足"}</b><span style={{ fontSize: 10, color: C.dim }}> ※相手TOで流れを切られていないか</span></div>
                <div>🔄 交代直後3本の得点率: <b style={{ color: C.warn }}>{learned.subRate !== null ? `${Math.round(learned.subRate * 100)}%` : "データ不足"}</b></div>
              </div>
              <div style={{ fontSize: 11, fontWeight: 900, color: C.dim, margin: "10px 0 6px" }}>⚙️ W_t 重みの自動補正</div>
              {learned.calib.length === 0 ? (
                <div style={{ fontSize: 12, color: C.dim }}>連続失点に偏るプレーはまだ検出されていません。</div>
              ) : learned.calib.map((c, i) => (
                <div key={i} style={{ fontSize: 12, lineHeight: 1.9 }}>
                  ・{c.play}: {c.current.toFixed(1)} → <b style={{ color: C.warn }}>{c.suggested.toFixed(1)}</b> <span style={{ fontSize: 10, color: C.dim }}>({c.note})</span>
                </div>
              ))}
              {learned.byServerN >= 12 && (<>
                <div style={{ fontSize: 11, fontWeight: 900, color: C.dim, margin: "10px 0 6px" }}>🔄 サーブ順別 得失点差(自チーム)</div>
                <div style={{ display: "grid", gridTemplateColumns: "repeat(6, 1fr)", gap: 6 }}>
                  {learned.byServer.map((s, i) => (
                    <div key={i} style={{ background: "#EEF2FA", borderRadius: 10, padding: "8px 2px", textAlign: "center" }}>
                      <div style={{ fontSize: 9, fontWeight: 900, color: C.dim }}>{roster.us[i].name}</div>
                      <div style={{ fontFamily: "'Baloo 2'", fontSize: 14, color: s.won - s.lost >= 0 ? C.us : C.them }}>{s.won - s.lost >= 0 ? "+" : ""}{s.won - s.lost}</div>
                    </div>
                  ))}
                </div>
              </>)}
            </div>
          ) : (
            <div style={{ ...panel, fontSize: 12, color: C.dim, lineHeight: 1.8 }}>
              まだ学習データがありません(10ラリー以上で学習開始)。<br />
              📺 観戦・学習モードでプロや春高の試合を記録するか、下のインポートから試合JSONを追加してください。
            </div>
          )}

          {/* ★連鎖の型ライブラリ(崩れ/反撃パターンの自動発見) */}
          <div style={{ ...panel, border: "1px solid #B66EFF44" }}>
            <div style={{ fontSize: 12, color: "#B66EFF", fontWeight: 800, marginBottom: 4 }}>🔗 連続失点・連続得点のきっかけ</div>
            <div style={{ fontSize: 10, color: C.dim, lineHeight: 1.7, marginBottom: 10 }}>
              蓄積データから連続失点(崩れ)・連続得点(反撃)の引き金になったプレーを自動抽出。試合中の「連続失点の危険度」に使います。
            </div>
            {!patterns.ready ? (
              <div style={{ fontSize: 12, color: C.dim }}>
                崩れパターンはまだ検出されていません(連続失点の試合データが2件以上で発見開始)。データが少ない間は、連続失点の本数と失点の内容だけで危険度を出します。
              </div>
            ) : (<>
              <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 8, textAlign: "center", marginBottom: 10 }}>
                <div style={{ background: "#EEF2FA", borderRadius: 12, padding: 10 }}>
                  <div style={{ fontFamily: "'Baloo 2'", fontSize: 24, color: C.them }}>{patterns.collapseCount}</div>
                  <div style={{ fontSize: 9, color: C.dim }}>検出した崩れ(3連続失点〜)</div>
                </div>
                <div style={{ background: "#EEF2FA", borderRadius: 12, padding: 10 }}>
                  <div style={{ fontFamily: "'Baloo 2'", fontSize: 24, color: C.us }}>{patterns.comebackCount}</div>
                  <div style={{ fontSize: 9, color: C.dim }}>検出した反撃(3連続得点〜)</div>
                </div>
              </div>
              {patterns.topTriggers.length > 0 && (<>
                <div style={{ fontSize: 11, fontWeight: 900, color: C.them, marginBottom: 6 }}>⚡ 崩れの引き金 — このプレーから連鎖が始まりやすい</div>
                {patterns.topTriggers.map((t, i) => (
                  <div key={i} style={{ display: "flex", alignItems: "center", gap: 8, marginBottom: 6, fontSize: 12 }}>
                    <span style={{ width: 90, fontWeight: 800 }}>{t.play}</span>
                    <div style={{ flex: 1, height: 9, background: "#EEF2FA", borderRadius: 5, overflow: "hidden" }}>
                      <div style={{ width: `${t.pct * 100}%`, height: "100%", background: C.them, borderRadius: 5 }} />
                    </div>
                    <span style={{ fontFamily: "'Baloo 2'", width: 38, textAlign: "right", color: C.them }}>{Math.round(t.pct * 100)}%</span>
                  </div>
                ))}
              </>)}
              {patterns.topComeback.length > 0 && (
                <div style={{ fontSize: 11, lineHeight: 1.8, marginTop: 8 }}>
                  <span style={{ fontWeight: 900, color: C.us }}>🔥 反撃の口火: </span>
                  {patterns.topComeback.map(t => `${t.play}(${Math.round(t.pct * 100)}%)`).join(" / ")}
                </div>
              )}
              {patterns.pExtend[2] != null && (
                <div style={{ fontSize: 11, color: C.dim, marginTop: 8, lineHeight: 1.7 }}>
                  📈 2連続失点した時、3本目も失点して崩れに発展する確率: <b style={{ color: C.warn }}>{Math.round(patterns.pExtend[2] * 100)}%</b>(このチーム実測)
                </div>
              )}
            </>)}
          </div>

          {/* 戦術レポートはClaudeが無いと作れないため、APIキー設定時だけ表示 */}
          {apiKey && <div style={{ ...panel, border: `1px solid ${C.warn}44` }}>
            <div style={{ fontSize: 12, color: C.warn, fontWeight: 800, marginBottom: 10 }}>🎓 AI戦術レポート(学習データ→戦術知見)</div>
            {!scoutRep ? (
              <button style={btn(`linear-gradient(160deg, ${C.warn}, #e0a020)`, { color: "#1a1a1a", fontSize: 15, padding: "14px 8px" })} onClick={genScout} disabled={scoutLoading || !learned}>
                {scoutLoading ? "🎓 分析中…" : learned ? "🎓 学習データから戦術レポートを生成" : "学習データが必要です"}
              </button>
            ) : (
              <div style={{ animation: "slideUp .3s" }}>
                <div style={{ fontSize: 16, fontWeight: 900, color: C.warn, marginBottom: 8 }}>『{scoutRep.title}』</div>
                {scoutRep.points.map((p, i) => (
                  <div key={i} style={{ fontSize: 13, lineHeight: 1.8, display: "flex", gap: 8, marginBottom: 6 }}>
                    <span style={{ fontFamily: "'Baloo 2'", color: C.warn }}>{i + 1}</span><span>{p}</span>
                  </div>
                ))}
                <button style={{ background: "none", border: `1px solid ${C.line}`, color: C.dim, borderRadius: 10, padding: "8px 14px", cursor: "pointer", fontWeight: 700, fontSize: 12, marginTop: 6 }} onClick={() => setScoutRep(null)}>↻ 再生成</button>
              </div>
            )}
          </div>}

          {/* ★Claude API接続(任意)。未設定でもルールベース生成で状況対応の助言が出る */}
          <div style={panel}>
            <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center", marginBottom: 8 }}>
              <span style={{ fontSize: 12, color: C.dim, fontWeight: 800 }}>🔑 Claude API接続(任意)</span>
              <span style={{ fontSize: 10, fontWeight: 900, padding: "3px 10px", borderRadius: 8, background: apiKey ? "rgba(70,214,140,.15)" : "rgba(138,150,184,.15)", color: apiKey ? C.ok : C.dim }}>
                {apiKey ? "✓ 設定済み" : "未設定(AIなし)"}
              </span>
            </div>
            <input type="password" value={apiKey} onChange={e => saveApiKey(e.target.value.trim())} placeholder="sk-ant-..."
              style={{ width: "100%", boxSizing: "border-box", background: "#EEF2FA", border: `1px solid ${C.line}`, borderRadius: 10, color: C.txt, padding: "11px 10px", fontSize: 13, fontFamily: "monospace", outline: "none" }} />
            <div style={{ fontSize: 10, color: C.dim, marginTop: 6, lineHeight: 1.7 }}>
              設定すると、タイムアウトの判定・試合の振り返り・戦術レポートにAI(Claude)を使います。未設定のときはAIを使わず、記録したデータの集計だけを表示します。キーはこの端末のlocalStorageにのみ保存され、Anthropic以外には送信されません。
            </div>
          </div>

          <div style={panel}>
            <div style={{ fontSize: 12, color: C.dim, fontWeight: 800, marginBottom: 10 }}>💾 データ管理</div>
            <label style={{ ...btn(C.surf, { color: C.txt, fontSize: 13, padding: "12px 8px", display: "block", textAlign: "center", marginBottom: 8 }) }}>
              📥 試合JSONをインポート(プロ・春高の記録など)
              <input type="file" accept=".json,application/json" onChange={handleImport} style={{ display: "none" }} />
            </label>
            {importMsg && <div style={{ fontSize: 11, fontWeight: 800, color: importMsg.startsWith("✓") ? C.ok : C.warn, marginBottom: 8, textAlign: "center" }}>{importMsg}</div>}
            <button style={btn(C.surf, { color: C.txt, fontSize: 13, padding: "12px 8px", marginBottom: 8 })} onClick={exportLearn} disabled={!learnEntries.length}>
              💾 学習データ一式をエクスポート
            </button>
            <button style={btn(C.surf, { color: C.txt, fontSize: 13, padding: "12px 8px", marginBottom: 8 })} onClick={dedupeEntries} disabled={!learnEntries.length}>
              🧹 重複した試合を整理(同じ試合は1件に)
            </button>
            <div style={{ fontSize: 10, color: C.dim, marginBottom: 8, lineHeight: 1.7 }}>
              PC↔スマホで一式を何度インポートしても、取り込み済みの試合は自動でスキップされます(重複しません)。
            </div>
            <button style={btn(`linear-gradient(160deg, ${C.ok}, #1f9e73)`, { fontSize: 13, padding: "12px 8px", marginBottom: 10 })} onClick={exportAnalysisCsv} disabled={!learnEntries.length}>
              📊 TO効果の分析CSVを書き出す(研究用 / Q2)
            </button>
            <div style={{ fontSize: 10, color: C.dim, marginBottom: 8, lineHeight: 1.7 }}>
              各タイムアウトと「TOを取らなかった同等状況(対照)」を1行ずつ、状況(点差・連続失点・M値・サーブ権・警戒度・推奨有無)と直後結果(次3本得点・ラン停止・M回復)付きで出力。Excel等で「推奨TO vs 勘/無視 vs 対照」を比較できます。
            </div>
            <button style={btn(`linear-gradient(160deg, ${C.us}, #3a6fe0)`, { fontSize: 13, padding: "12px 8px", marginBottom: 10 })} onClick={exportMomentumCsv} disabled={!learnEntries.length}>
              📈 流れの予測力CSVを書き出す(研究用 / Q1)
            </button>
            <div style={{ fontSize: 10, color: C.dim, marginBottom: 8, lineHeight: 1.7 }}>
              各ラリー直前の「流れM(その時点までの情報のみ)」と、直後の結果(次1本を取れたか・直後3本の得点/収支)を1行ずつ出力。ベースラインの「直近3本得点率」も併記。Mが次の展開を予測できるか(Q1)、単純な直近成績を上回るかを統計検定できます。
            </div>
            {learnEntries.length === 0 ? (
              <div style={{ fontSize: 11, color: C.dim }}>保存された試合はありません。</div>
            ) : learnEntries.map(e => (
              <div key={e.id} style={{ display: "flex", alignItems: "center", gap: 8, fontSize: 12, padding: "7px 0", borderTop: `1px solid ${C.line}` }}>
                <button onClick={() => setViewEntry(e)} style={{ flex: 1, display: "flex", alignItems: "center", gap: 8, background: "none", border: "none", cursor: "pointer", textAlign: "left", padding: 0, fontFamily: "'M PLUS Rounded 1c', sans-serif", minWidth: 0 }}>
                  <span style={{ fontSize: 9, fontWeight: 900, padding: "3px 8px", borderRadius: 8, flexShrink: 0, background: e.source === "own" ? `${C.us}22` : "#B66EFF22", color: e.source === "own" ? C.us : "#7B5BE0" }}>
                    {e.source === "own" ? "自チーム" : "外部"}
                  </span>
                  <span style={{ flex: 1, fontWeight: 800, color: C.txt, overflow: "hidden", textOverflow: "ellipsis", whiteSpace: "nowrap" }}>{e.label}</span>
                  <span style={{ color: C.dim, fontSize: 10, flexShrink: 0 }}>{(e.sets || []).map(s => `${s.us}-${s.them}`).join(" / ")}</span>
                  <span style={{ color: C.us, fontSize: 14, flexShrink: 0 }}>›</span>
                </button>
                <button onClick={() => deleteEntry(e.id)} style={{ background: "none", border: "none", color: C.them, cursor: "pointer", fontSize: 13, flexShrink: 0 }}>🗑</button>
              </div>
            ))}
            <div style={{ fontSize: 10, color: C.dim, marginTop: 6 }}>各記録をタップすると、スコア・流れ・得点源などの詳細を見られます(試合モードの記録もここに入ります)。</div>
            <div style={{ fontSize: 10, color: C.dim, marginTop: 8, lineHeight: 1.7 }}>
              インポート形式: このアプリの「試合データをエクスポート」JSON、または学習バンドルJSON。別端末で春高等を記録→エクスポート→ここで取り込み、の運用ができます。
            </div>
          </div>
        </>) : mode === "form" ? (<>
          {/* ============ ★AIフォームラボ(リアルタイム骨格解析) ============ */}
          <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center" }}>
            <div style={{ fontWeight: 900, fontSize: 18 }}>🎥 AIフォームラボ</div>
            <button style={{ background: "none", border: `1px solid ${C.line}`, color: C.dim, borderRadius: 10, padding: "6px 14px", cursor: "pointer", fontWeight: 700, fontSize: 12 }} onClick={() => setMode("home")}>← ホーム</button>
          </div>
          <div style={{ fontSize: 12, color: C.dim, lineHeight: 1.7 }}>
            カメラまたは動画から骨格を<b style={{ color: C.txt }}>端末内でリアルタイムAI解析</b>。オーバーハンドスイングを自動検出して採点します。プロの動画を分析して「お手本」に登録すれば、自分のフォームと数値で比較できます。
          </div>

          <div style={panel}>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr auto", gap: 8, alignItems: "center" }}>
              {["スパイク", "サーブ"].map(k => (
                <button key={k} onClick={() => setFormKind(k)}
                  style={btn(formKind === k ? `linear-gradient(160deg, ${C.us}, #2456c9)` : "#232d47", { padding: "10px 8px", fontSize: 13, border: formKind === k ? `2px solid ${C.warn}` : "2px solid transparent" })}>
                  {k === "スパイク" ? "💥" : "🎯"} {k}
                </button>
              ))}
              <input value={heightCm} onChange={e => setHeightCm(e.target.value.replace(/[^0-9]/g, ""))} maxLength={3} placeholder="身長cm"
                style={{ width: 70, background: "#EEF2FA", border: `1px solid ${C.line}`, borderRadius: 10, color: C.txt, padding: "10px 8px", fontSize: 13, fontWeight: 700, fontFamily: "'M PLUS Rounded 1c', sans-serif", outline: "none", textAlign: "center" }} />
            </div>
            {/* ★検出精度モード(モデル切替) */}
            <div style={{ display: "grid", gridTemplateColumns: "auto 1fr 1fr 1fr", gap: 6, alignItems: "center", marginTop: 8 }}>
              <span style={{ fontSize: 10, color: C.dim, fontWeight: 800, paddingRight: 4 }}>検出精度</span>
              {[["lite", "軽量"], ["full", "標準"], ["heavy", "高精度"]].map(([m, lbl]) => (
                <button key={m} onClick={() => setFormModel(m)} disabled={formStatus !== "idle"}
                  style={btn(formModel === m ? "linear-gradient(160deg, #1f5e40, #174530)" : "#232d47", {
                    padding: "8px 4px", fontSize: 11,
                    border: formModel === m ? `1px solid ${C.ok}` : "1px solid transparent",
                    opacity: formStatus !== "idle" ? 0.5 : 1,
                  })}>
                  {lbl}
                </button>
              ))}
            </div>
            <div style={{ fontSize: 9, color: C.dim, marginTop: 4 }}>カメラのリアルタイム解析=軽量(推奨)、撮影済み動画の分析=標準/高精度がおすすめ。停止中のみ変更できます。</div>
          </div>

          <div style={{ ...panel, padding: 10 }}>
            <div style={{ position: "relative", borderRadius: 14, overflow: "hidden", background: "#000", minHeight: 180, cursor: formStatus === "running" ? "crosshair" : "default" }}
              onClick={e => {
                // ★映像をタップ→その位置に最も近い人を計測対象に切替
                if (formStatus !== "running") return;
                const r = e.currentTarget.getBoundingClientRect();
                let x = (e.clientX - r.left) / r.width;
                const y = (e.clientY - r.top) / r.height;
                if (mirror) x = 1 - x;
                tapRef.current = { x, y };
              }}>
              <video ref={videoRef} playsInline muted style={{ width: "100%", display: "block", transform: mirror ? "scaleX(-1)" : "none" }} />
              <canvas ref={canvasRef} style={{ position: "absolute", inset: 0, width: "100%", height: "100%", transform: mirror ? "scaleX(-1)" : "none", pointerEvents: "none" }} />
              <span style={{ position: "absolute", top: 8, left: 8, fontSize: 10, fontWeight: 900, padding: "4px 10px", borderRadius: 8, background: "rgba(10,15,30,.8)", color: formStatus === "running" ? C.ok : formStatus === "loading" ? C.warn : C.dim }}>
                {formStatus === "running" ? `● 解析中(端末内)${liveM?.fps ? ` ${liveM.fps}fps` : ""}` : formStatus === "loading" ? "◌ AIエンジン読込中…" : "○ 停止中"}
              </span>
              {formStatus === "running" && trackQuality && (
                <span style={{ position: "absolute", top: 8, right: 8, fontSize: 10, fontWeight: 900, padding: "4px 10px", borderRadius: 8, background: "rgba(10,15,30,.8)", color: trackQuality === "good" ? C.ok : C.warn }}>
                  {trackQuality === "good" ? "🟢 全身検出中" : trackQuality === "upper" ? "🟡 上半身のみ検出中" : "🟠 体が映っていません"}
                </span>
              )}
              {formStatus === "running" && poseCount > 1 && (
                <span style={{ position: "absolute", bottom: 8, left: 8, fontSize: 10, fontWeight: 900, padding: "4px 10px", borderRadius: 8, background: "rgba(10,15,30,.8)", color: C.warn, animation: "pulse 1.6s infinite" }}>
                  👥 {poseCount}人検出中 — 計測したい選手をタップ
                </span>
              )}
              {formStatus === "idle" && !formErr && (
                <div style={{ position: "absolute", inset: 0, display: "flex", alignItems: "center", justifyContent: "center", fontSize: 36 }}>🤸</div>
              )}
            </div>
            {formErr && <div style={{ fontSize: 11, fontWeight: 800, color: C.them, marginTop: 8, lineHeight: 1.7 }}>⚠ {formErr}</div>}
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 8, marginTop: 10 }}>
              <button style={btn(`linear-gradient(160deg, ${C.us}, #2456c9)`, { fontSize: 13, padding: "13px 6px" })} onClick={() => startForm("camera")} disabled={formStatus === "loading"}>
                📷 カメラで分析
              </button>
              <label style={btn(C.surf, { color: C.txt, fontSize: 13, padding: "13px 6px", textAlign: "center", display: "block" })}>
                📁 動画ファイルを分析
                <input type="file" accept="video/*" style={{ display: "none" }}
                  onChange={e => { const f = e.target.files?.[0]; if (f) startForm("file", f); e.target.value = ""; }} />
              </label>
            </div>
            {hasLastFile && formStatus !== "running" && (
              <button style={btn(C.surf, { color: C.txt, fontSize: 13, padding: "12px 6px", marginTop: 8 })}
                onClick={remeasure} disabled={formStatus === "loading"}>
                🔁 同じ動画をもう一度測定
              </button>
            )}
            {formStatus === "running" && (
              <div style={{ display: "grid", gridTemplateColumns: formSource === "camera" ? "1fr 1fr" : "1fr", gap: 8, marginTop: 8 }}>
                {formSource === "camera" && (
                  <button style={btn(C.surf, { color: C.txt, fontSize: 13, padding: "11px 6px" })}
                    onClick={() => { const next = camFacing === "user" ? "environment" : "user"; setCamFacing(next); startForm("camera", null, next); }}>
                    🔄 {camFacing === "user" ? "外カメラへ" : "内カメラへ"}切替
                  </button>
                )}
                <button style={btn("#FFECEC", { fontSize: 13, padding: "11px 6px", color: C.them, border: "1px solid #FFD9D9" })} onClick={stopForm}>⏹ 停止</button>
              </div>
            )}
            <div style={{ fontSize: 10, color: C.dim, marginTop: 8, lineHeight: 1.7 }}>
              💡 全身(頭〜足首)が映る位置にカメラを置いてください。角度の計測は3D推定のため正面・斜めからでも可能ですが、おすすめは利き腕側の真横です。👥 複数人が映っている場合、緑の骨格が計測対象です — 映像内の計測したい選手をタップすると切り替わります。📁 動画ファイルは精度優先で自動スロー再生されます。🔒 映像は端末内で処理され、外部には一切送信されません。
            </div>
          </div>

          {liveM && (
            <div style={panel}>
              <div style={{ fontSize: 12, color: C.dim, fontWeight: 800, marginBottom: 8 }}>📡 ライブ計測</div>
              <div style={{ display: "grid", gridTemplateColumns: "repeat(4, 1fr)", gap: 8, textAlign: "center" }}>
                {[
                  ["打点", `${liveM.wristH > 0 ? "+" : ""}${Math.round(liveM.wristH * 100)}%`, liveM.wristH > 0.1 ? C.ok : C.dim],
                  ["肘", `${liveM.elbow}°`, liveM.elbow > 150 ? C.ok : C.dim],
                  ["膝", `${liveM.knee}°`, liveM.knee < 140 ? C.ok : C.dim],
                  ["跳躍", `${Math.round(liveM.jump * 100)}%`, liveM.jump > 0.06 ? C.ok : C.dim],
                ].map(([lbl, v, col]) => (
                  <div key={lbl} style={{ background: "#EEF2FA", borderRadius: 12, padding: "8px 4px" }}>
                    <div style={{ fontFamily: "'Baloo 2'", fontSize: 18, color: col }}>{v}</div>
                    <div style={{ fontSize: 9, color: C.dim }}>{lbl}</div>
                  </div>
                ))}
              </div>
            </div>
          )}

          <div style={panel}>
            <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center", marginBottom: 8 }}>
              <span style={{ fontSize: 12, color: C.dim, fontWeight: 800 }}>🏐 検出スイング: {reps.length}本</span>
              {repAvg && <span style={{ fontFamily: "'Baloo 2'", fontSize: 22, color: repAvg.score >= 70 ? C.ok : repAvg.score >= 45 ? C.warn : C.them }}>平均 {Math.round(repAvg.score)}点</span>}
            </div>
            {repAvg && (
              <div style={{ background: "#EEF2FA", borderRadius: 14, padding: "10px 12px", marginBottom: 10 }}>
                <div style={{ fontSize: 10, color: C.dim, fontWeight: 800, marginBottom: 8 }}>📋 採点の内訳 — どこで点を取れて、どこで落としたか</div>
                {repBreakdown({ maxSpeed: repAvg.speed, maxWristH: repAvg.hit, minElbow: repAvg.cock, elbowAtMax: repAvg.elbow, minKnee: repAvg.knee, maxJump: repAvg.jump }).map(b => {
                  const ratio = b.info ? 0 : b.earned / b.max;
                  const col = b.info ? C.dim : ratio >= 0.7 ? C.ok : ratio >= 0.4 ? C.warn : C.them;
                  const valText = (b.info && b.missing) ? "—" : `${b.val}${b.unit}`;
                  return (
                    <div key={b.key} style={{ display: "flex", alignItems: "center", gap: 8, marginBottom: 6, opacity: b.info ? 0.65 : 1 }}>
                      <span style={{ width: 72, fontSize: 11, fontWeight: 700 }}>{b.key}</span>
                      <span style={{ fontFamily: "'Baloo 2'", fontSize: 12, width: 42, textAlign: "right", color: col }}>{valText}</span>
                      <span style={{ flex: 1, height: 9, background: "#FFFFFF", borderRadius: 5, overflow: "hidden", position: "relative" }}>
                        {!b.info && <span style={{ display: "block", height: "100%", width: `${ratio * 100}%`, background: col, borderRadius: 5, transition: "width .4s" }} />}
                      </span>
                      <span style={{ fontFamily: "'Baloo 2'", fontSize: 11, width: 44, textAlign: "right", color: C.dim }}>{b.info ? "参考" : `${Math.round(b.earned)}/${b.max}`}</span>
                    </div>
                  );
                })}
                <div style={{ fontSize: 9, color: C.dim, marginTop: 4, lineHeight: 1.6 }}>採点はインパクト姿勢(打点・肘の伸び・テイクバック・沈み込み)で100点。振り速度とジャンプはスマホでの計測が不安定なため<b>参考値(採点対象外)</b>です。目標値: 打点+45% / 伸び175° / 引き85°以下 / 沈み95°以下</div>
              </div>
            )}
            {reps.length === 0 ? (
              <div style={{ fontSize: 12, color: C.dim }}>カメラか動画を開始してスイングすると、自動で1本ずつ検出・採点されます。</div>
            ) : (<>
              {[...reps].reverse().slice(0, 8).map((r, i) => (
                <div key={r.t} style={{ display: "flex", gap: 8, fontSize: 11, padding: "6px 0", borderTop: i ? `1px solid ${C.line}` : "none", alignItems: "center" }}>
                  <span style={{ fontFamily: "'Baloo 2'", color: C.dim, width: 24 }}>#{reps.length - i}</span>
                  <span style={{ fontFamily: "'Baloo 2'", fontSize: 16, width: 44, color: r.score >= 70 ? C.ok : r.score >= 45 ? C.warn : C.them }}>{r.score}点</span>
                  <span style={{ flex: 1, color: C.dim }}>振り{(r.maxSpeed ?? 0).toFixed(1)} / 打点+{Math.round(r.maxWristH * 100)}% / 引き{Math.round(r.minElbow ?? 150)}° / 伸び{Math.round(r.elbowAtMax)}° / 膝{Math.round(r.minKnee)}° / 跳{Math.round(r.maxJump * 100)}%{jumpCmOf(r.maxJump)}</span>
                  <button onClick={() => deleteRep(r.t)} title="この1本を削除(誤検出など)"
                    style={{ background: "none", border: "none", color: C.them, cursor: "pointer", fontSize: 14, flexShrink: 0, padding: "0 2px" }}>🗑</button>
                </div>
              ))}
              {reps.length > 8 && <div style={{ fontSize: 10, color: C.dim, marginTop: 4 }}>…ほか{reps.length - 8}本(平均には全{reps.length}本を反映)</div>}
              <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 8, marginTop: 10 }}>
                <button style={btn("linear-gradient(160deg, #1f5e40, #174530)", { fontSize: 12, padding: "11px 6px", border: `1px solid ${C.ok}` })} onClick={addFormRef}>
                  ⭐ この平均を{formKind}のお手本に登録
                </button>
                <button style={btn(C.surf, { color: C.txt, fontSize: 12, padding: "11px 6px" })} onClick={() => { setReps([]); setFormAdvice(null); }}>
                  🗑 スイングをクリア
                </button>
              </div>
            </>)}
          </div>

          {/* ★お手本リスト(追加・削除・ON/OFF) */}
          <div style={{ ...panel, border: `1px solid ${C.warn}44` }}>
            <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center", marginBottom: 4 }}>
              <span style={{ fontSize: 12, color: C.warn, fontWeight: 800 }}>⭐ お手本リスト</span>
              {presetsMissing && (
                <button onClick={restorePresets} style={{ background: "none", border: `1px solid ${C.line}`, color: C.dim, borderRadius: 8, padding: "4px 10px", cursor: "pointer", fontWeight: 700, fontSize: 10 }}>
                  ↺ プリセットを復元
                </button>
              )}
            </div>
            {formRefs.length === 0 ? (
              <div style={{ fontSize: 12, color: C.dim, padding: "6px 0" }}>お手本がありません。スイングを検出して「お手本に登録」するか、プリセットを復元してください。</div>
            ) : formRefs.map(r => (
              <div key={r.id} style={{ display: "flex", alignItems: "center", gap: 8, padding: "8px 0", borderTop: `1px solid ${C.line}` }}>
                <button onClick={() => toggleFormRef(r.id)} title={r.enabled ? "比較に使用中" : "OFF"}
                  style={{ width: 40, height: 22, borderRadius: 11, border: "none", cursor: "pointer", position: "relative", background: r.enabled ? C.ok : "#232d47", flexShrink: 0, padding: 0 }}>
                  <span style={{ position: "absolute", top: 2, left: r.enabled ? 20 : 2, width: 18, height: 18, borderRadius: "50%", background: "#fff", transition: "left .15s" }} />
                </button>
                <span style={{ fontSize: 9, fontWeight: 900, padding: "3px 8px", borderRadius: 8, flexShrink: 0, background: r.kind === "スパイク" ? `${C.us}22` : `${C.warn}22`, color: r.kind === "スパイク" ? C.us : C.warn }}>
                  {r.kind === "スパイク" ? "💥" : "🎯"} {r.kind}
                </span>
                <span style={{ flex: 1, minWidth: 0 }}>
                  {editingRef?.id === r.id ? (
                    <span style={{ display: "flex", gap: 6 }}>
                      <input value={editingRef.label} onChange={e => setEditingRef({ id: r.id, label: e.target.value })} maxLength={20} autoFocus
                        onKeyDown={e => { if (e.key === "Enter" && editingRef.label.trim()) { renameFormRef(r.id, editingRef.label.trim()); setEditingRef(null); } }}
                        style={{ flex: 1, minWidth: 0, background: "#EEF2FA", border: `1px solid ${C.warn}`, borderRadius: 8, color: C.txt, padding: "6px 8px", fontSize: 12, fontWeight: 700, fontFamily: "'M PLUS Rounded 1c', sans-serif", outline: "none" }} />
                      <button onClick={() => { if (editingRef.label.trim()) renameFormRef(r.id, editingRef.label.trim()); setEditingRef(null); }}
                        style={{ background: C.ok, border: "none", color: "#fff", borderRadius: 8, padding: "0 10px", cursor: "pointer", fontWeight: 900, fontSize: 12, flexShrink: 0 }}>✓</button>
                    </span>
                  ) : (<>
                    <span style={{ fontWeight: 800, fontSize: 12 }}>{r.label}{r.n === "推定" && <span style={{ fontSize: 9, color: C.dim, fontWeight: 700 }}>(推定値)</span>}</span><br />
                    <span style={{ color: C.dim, fontSize: 10 }}>打点+{Math.round(r.hit * 100)}% / 肘{Math.round(r.elbow)}° / 膝{Math.round(r.knee)}° / 跳{Math.round(r.jump * 100)}%</span>
                  </>)}
                </span>
                {editingRef?.id !== r.id && (
                  <button onClick={() => setEditingRef({ id: r.id, label: r.label })} title="名前を変更"
                    style={{ background: "none", border: "none", color: C.dim, cursor: "pointer", fontSize: 13, flexShrink: 0 }}>✏</button>
                )}
                <button onClick={() => deleteFormRef(r.id)} style={{ background: "none", border: "none", color: C.them, cursor: "pointer", fontSize: 13, flexShrink: 0 }}>🗑</button>
              </div>
            ))}
            <div style={{ fontSize: 10, color: C.dim, marginTop: 6, lineHeight: 1.7 }}>
              ONのお手本が現在の種目と一致すると下に比較が出ます(同じ種目でONは1つ)。プロの動画を「📁 動画ファイルを分析」→「⭐ お手本に登録」で実測のお手本を追加できます。プリセットは公開データからの推定値です。
            </div>
            {activeRef && (
              <div style={{ marginTop: 10, background: "#EEF2FA", borderRadius: 14, padding: 12 }}>
                <div style={{ fontSize: 11, color: C.warn, fontWeight: 800, marginBottom: 8 }}>📊 「{activeRef.label}」との比較</div>
                {!repAvg ? (
                  <div style={{ fontSize: 11, color: C.dim }}>スイングを検出すると差分が表示されます。</div>
                ) : (() => {
                  // 振り・引きはお手本側にも値がある時だけ比較(プリセットは未保持なので自動的に4項目)
                  const rows = [
                    activeRef.speed != null && ["振り", repAvg.speed - activeRef.speed, "", false],
                    ["打点", (repAvg.hit - activeRef.hit) * 100, "%", false],
                    activeRef.cock != null && ["引き", repAvg.cock - activeRef.cock, "°", true],
                    ["肘", repAvg.elbow - activeRef.elbow, "°", false],
                    ["膝", repAvg.knee - activeRef.knee, "°", true],
                    ["跳躍", (repAvg.jump - activeRef.jump) * 100, "%", false],
                  ].filter(Boolean);
                  return (
                    <div style={{ display: "grid", gridTemplateColumns: `repeat(${rows.length <= 4 ? rows.length : 3}, 1fr)`, gap: 8, textAlign: "center" }}>
                      {rows.map(([lbl, d, unit, lowerBetter]) => {
                        const good = lowerBetter ? d <= 0 : d >= 0;
                        const show = unit === "" ? (d >= 0 ? "+" : "") + d.toFixed(1) : (d >= 0 ? "+" : "") + Math.round(d) + unit;
                        return (
                          <div key={lbl} style={{ background: "#FFFFFF", borderRadius: 12, padding: "8px 4px" }}>
                            <div style={{ fontFamily: "'Baloo 2'", fontSize: 16, color: good ? C.ok : C.them }}>{show}</div>
                            <div style={{ fontSize: 9, color: C.dim }}>{lbl}</div>
                          </div>
                        );
                      })}
                    </div>
                  );
                })()}
              </div>
            )}
          </div>

          <div style={{ ...panel, border: `1px solid ${C.us}44` }}>
            <div style={{ fontSize: 12, color: C.us, fontWeight: 800, marginBottom: 10 }}>🤖 AIフォームコーチ</div>
            {!formAdvice ? (
              <button style={btn(`linear-gradient(160deg, ${C.us}, #2456c9)`, { fontSize: 14, padding: "13px 8px" })} onClick={genFormAdvice} disabled={!repAvg || formAdviceLoading}>
                {formAdviceLoading ? "🤖 フォームを分析中…" : repAvg ? "🤖 計測データから改善アドバイスをもらう" : "スイングを検出すると利用できます"}
              </button>
            ) : (
              <div style={{ animation: "slideUp .3s" }}>
                {formAdvice.map((p, i) => (
                  <div key={i} style={{ fontSize: 13, lineHeight: 1.8, display: "flex", gap: 8, marginBottom: 8 }}>
                    <span style={{ fontFamily: "'Baloo 2'", color: C.us }}>{i + 1}</span><span>{p}</span>
                  </div>
                ))}
                <button style={{ background: "none", border: `1px solid ${C.line}`, color: C.dim, borderRadius: 10, padding: "8px 14px", cursor: "pointer", fontWeight: 700, fontSize: 12 }} onClick={() => setFormAdvice(null)}>↻ 再分析</button>
              </div>
            )}
          </div>
        </>) : mode === "setup" ? (<>
          {/* ============ 初期ローテーション設定(コート型UI) ============ */}
          <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center" }}>
            <div style={{ fontWeight: 900, fontSize: 18 }}>{matchKind === "scout" ? "📺" : "🏐"} SET {setNo} — 初期ローテーション設定</div>
            {setNo === 1 && archived.length === 0 && (
              <button style={{ background: "none", border: `1px solid ${C.line}`, color: C.dim, borderRadius: 10, padding: "6px 14px", cursor: "pointer", fontWeight: 700, fontSize: 12 }} onClick={goHome}>← ホーム</button>
            )}
          </div>
          {matchKind === "scout" && (
            <div style={{ background: "#B66EFF18", border: "1px solid #B66EFF55", borderRadius: 16, padding: "10px 14px", fontSize: 11, fontWeight: 700, color: "#d9b8ff", lineHeight: 1.8 }}>
              📺 観戦・学習モード: 注目するチームを「自チーム」として記録してください。試合終了時に自動で学習データに追加されます(タイムアウトの提案は出ません)。
            </div>
          )}
          <div style={{ fontSize: 12, color: C.dim, lineHeight: 1.7 }}>
            デフォルトは<b style={{ color: C.txt }}>対角配置</b>(P1-P4/P2-P5/P3-P6: レフト⇔レフト、センター⇔センター、セッター⇔ライト)。カードを2枚タップすると入れ替えできます。P1が最初のサーバーです。
          </div>

          {/* ★試合タイトル(SET1のみ。記録時の名前になる) */}
          {setNo === 1 && archived.length === 0 && (
            <div style={panel}>
              <div style={{ fontSize: 12, color: C.dim, fontWeight: 800, marginBottom: 8 }}>📝 試合名(任意 — 記録の名前になります)</div>
              <input value={matchTitle} onChange={e => setMatchTitle(e.target.value)} maxLength={24}
                placeholder={matchKind === "scout" ? "例: 春高決勝 ○○高 vs △△高" : "例: 練習試合 vs ○○中"}
                style={{ width: "100%", boxSizing: "border-box", background: C.surf, border: `1px solid ${C.line}`, borderRadius: 12, color: C.txt, padding: "11px 12px", fontSize: 14, fontWeight: 700, fontFamily: "'M PLUS Rounded 1c', sans-serif", outline: "none" }} />
            </div>
          )}

          <div style={panel}>
            <div style={{ fontSize: 12, color: C.dim, fontWeight: 800, marginBottom: 8 }}>最初のサーブ権</div>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 10 }}>
              {["us", "them"].map(t => (
                <button key={t} onClick={() => setFirstServe(t)}
                  style={btn(firstServe === t ? (t === "us" ? `linear-gradient(160deg, ${C.us}, #2456c9)` : `linear-gradient(160deg, ${C.them}, #c22a20)`) : "#232d47", {
                    padding: "14px 8px", fontSize: 15,
                    border: firstServe === t ? `2px solid ${C.warn}` : "2px solid transparent",
                  })}>
                  {t === "us" ? "🔵 自チーム" : "🔴 相手チーム"}{firstServe === t ? " 🏐" : ""}
                </button>
              ))}
            </div>
          </div>

          {/* ★セットの先取点数(15点制・21点制などに変更可能) */}
          <div style={panel}>
            <div style={{ fontSize: 12, color: C.dim, fontWeight: 800, marginBottom: 8 }}>
              セットの先取点数(2点差制)
              {setNo === 5 && <span style={{ color: C.warn, marginLeft: 8 }}>💡 第5セットは15点制が一般的です</span>}
            </div>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr 1fr auto", gap: 8, alignItems: "center" }}>
              {[15, 21, 25].map(t => (
                <button key={t} onClick={() => setSetTarget(t)}
                  style={btn(setTarget === t ? `linear-gradient(160deg, ${C.us}, #2456c9)` : "#232d47", {
                    padding: "12px 6px", fontSize: 16, fontFamily: "'Baloo 2'",
                    border: setTarget === t ? `2px solid ${C.warn}` : "2px solid transparent",
                  })}>
                  {t}点
                </button>
              ))}
              <input value={setTarget || ""} inputMode="numeric" placeholder="自由"
                onChange={e => { const v = parseInt(e.target.value.replace(/[^0-9]/g, ""), 10); setSetTarget(isNaN(v) ? 0 : Math.min(99, v)); }}
                style={{
                  width: 64, background: "#EEF2FA", borderRadius: 10, color: C.txt, padding: "12px 8px",
                  fontSize: 16, fontWeight: 700, fontFamily: "'Baloo 2'", outline: "none", textAlign: "center",
                  border: [15, 21, 25].includes(setTarget) ? `1px solid ${C.line}` : `2px solid ${C.warn}`,
                }} />
            </div>
            <div style={{ fontSize: 10, color: C.dim, marginTop: 6 }}>勝率予測・タイムアウト判定・セットポイント表示すべてがこの点数に合わせて動きます。</div>
          </div>

          {renderCourtSetup("us")}
          {/* 相手チーム設定は折りたたみ(既定=閉)。番号だけサッと入れたい時だけ開く */}
          <button onClick={() => setShowThem(v => !v)}
            style={{ width: "100%", background: showThem ? "#FFECEC" : C.surf, border: `1px solid ${showThem ? C.them + "55" : C.line}`, color: showThem ? C.them : C.dim, borderRadius: 14, padding: "12px 10px", cursor: "pointer", fontWeight: 900, fontSize: 13 }}>
            {showThem ? "▲ 相手チームの設定を閉じる" : "▼ 相手チームを設定する(任意・番号だけでOK)"}
          </button>
          {showThem && renderCourtSetup("them")}

          {/* ★AIローテ最適化(学習データより) */}
          {matchKind === "match" && learnApply && learned && learned.byServerN >= 24 && (() => {
            const best = bestServeOrder(lineup.us, learned.byServer);
            return (
              <div style={{ ...panel, border: `1px solid ${C.ok}44` }}>
                <div style={{ fontSize: 12, color: C.ok, fontWeight: 800, marginBottom: 8 }}>🧠 サーブ順の提案(過去{learned.byServerN}ラリーの学習より)</div>
                {best.offset === 0 ? (
                  <div style={{ fontSize: 12, lineHeight: 1.8 }}>✓ 現在のサーブ順は過去データ上ベストの並びです。</div>
                ) : (<>
                  <div style={{ fontSize: 12, lineHeight: 1.8 }}>
                    <b style={{ color: C.warn }}>{roster.us[lineup.us[best.offset]].name}</b> をP1(最初のサーバー)にする並びの方が、序盤の期待得失点が有利です。
                  </div>
                  <button style={btn("linear-gradient(160deg, #1f5e40, #174530)", { fontSize: 13, padding: "12px 8px", marginTop: 8, border: `1px solid ${C.ok}` })}
                    onClick={() => setLineup(l => ({ ...l, us: l.us.map((_, i) => l.us[(best.offset + i) % 6]) }))}>
                    ✓ この並びに回す(対角は維持)
                  </button>
                </>)}
                <div style={{ fontSize: 9, color: C.dim, marginTop: 6 }}>※サーブ順の開始位置だけを回すため、対角関係は崩れません。</div>
              </div>
            );
          })()}

          <button style={btn(`linear-gradient(160deg, ${C.us}, #2456c9)`, { fontSize: 20, fontWeight: 900, boxShadow: `0 6px 24px ${C.us}55` })}
            onPointerDown={press} onPointerUp={release} onPointerLeave={release}
            onClick={() => { setSelSlot(null); if (matchKind === "match" && setNo === 1) saveRoster(); setSetTarget(t => t >= 5 ? t : SET_TARGET); setMode("game"); }}>
            {matchKind === "scout" ? "📺 記録開始!" : `🏐 SET ${setNo} 開始!`}{setTarget >= 5 ? `(${setTarget}点先取)` : ""}
          </button>
        </>) : mode === "game" ? (<>
          {/* ===== ヘッダー ===== */}
          <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center" }}>
            <div style={{ fontSize: 11, color: C.dim, fontWeight: 700 }}>
              🏐 サーブ: <span style={{ color: rot.serving === "us" ? C.us : C.them, fontWeight: 900 }}>
                {rot.serving === "us" ? "自チーム" : "相手"} {pName(serverOf(rot.serving))}
              </span>(P1)
            </div>
            <div style={{ display: "flex", gap: 6, alignItems: "center" }}>
              {matchKind === "scout" && (
                <span style={{ fontSize: 10, fontWeight: 900, color: "#B66EFF", border: "1px solid #B66EFF55", borderRadius: 8, padding: "5px 8px" }}>📺 学習記録中</span>
              )}
              <button style={{ background: voiceOn ? C.warn : "none", border: `1px solid ${voiceOn ? C.warn : C.line}`, color: voiceOn ? "#1a1a1a" : C.dim, borderRadius: 10, padding: "6px 10px", cursor: "pointer", fontWeight: 900, fontSize: 12 }}
                onClick={() => setVoiceOn(v => !v)} title="音声読み上げ">
                {voiceOn ? "🔊 音声ON" : "🔇 音声"}
              </button>
              <button style={{ background: "none", border: `1px solid ${C.line}`, color: C.dim, borderRadius: 10, padding: "6px 10px", cursor: "pointer", fontWeight: 700, fontSize: 12 }}
                onClick={() => setMode("setup")} disabled={rallies.length > 0}>
                {rallies.length > 0 ? "🔒" : "⚙"} ローテ
              </button>
            </div>
          </div>

          {/* ===== スコアボード ===== */}
          <div style={{ ...panel, padding: "16px 18px", boxShadow: `0 0 40px ${auraColor}`, transition: "box-shadow 1s" }}>
            <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center" }}>
              <div style={{ textAlign: "center", flex: 1 }}>
                <div style={{ fontSize: 11, color: C.us, fontWeight: 800, letterSpacing: 3 }}>自チーム{rot.serving === "us" && " 🏐"}</div>
                <div key={`u${us}`} style={{ fontFamily: "'Baloo 2'", fontSize: 58, fontWeight: 700, lineHeight: 1, animation: "pop .45s", textShadow: `0 0 24px ${C.us}66` }}>{us}</div>
              </div>
              <div style={{ textAlign: "center" }}>
                <div style={{ fontFamily: "'Baloo 2'", color: C.dim, fontSize: 18 }}>SET {setNo}</div>
                <div style={{ fontSize: 9, color: C.dim, fontWeight: 700 }}>{setTarget}点先取</div>
                <div style={{ fontFamily: "'Baloo 2'", fontSize: 13, color: C.dim }}>
                  <span style={{ color: C.us }}>{setsWon.us}</span> - <span style={{ color: C.them }}>{setsWon.them}</span>
                </div>
                <div style={{ fontSize: 22, animation: "floatBall 2.4s ease-in-out infinite" }}>🏐</div>
                <div style={{ display: "flex", gap: 4, justifyContent: "center", marginTop: 4 }}>
                  {Array.from({ length: MAX_TIMEOUTS }, (_, i) => (
                    <span key={i} style={{ width: 14, height: 6, borderRadius: 3, background: i < timeoutsLeft ? C.warn : C.line }} />
                  ))}
                </div>
                <div style={{ fontSize: 9, color: C.dim, marginTop: 2 }}>TO残り</div>
              </div>
              <div style={{ textAlign: "center", flex: 1 }}>
                <div style={{ fontSize: 11, color: C.them, fontWeight: 800, letterSpacing: 3 }}>相手{rot.serving === "them" && " 🏐"}</div>
                <div key={`t${them}`} style={{ fontFamily: "'Baloo 2'", fontSize: 58, fontWeight: 700, lineHeight: 1, animation: "pop .45s", textShadow: `0 0 24px ${C.them}66` }}>{them}</div>
              </div>
            </div>

            {/* ★リアルタイム勝率(モンテカルロ予測) */}
            <div style={{ marginTop: 12 }}>
              <div style={{ display: "flex", justifyContent: "space-between", fontSize: 10, color: C.dim, marginBottom: 4 }}>
                <span>📈 セット獲得確率(予測)</span>
                <span style={{ fontFamily: "'Baloo 2'", fontSize: 15, fontWeight: 700, color: wp >= 0.5 ? C.us : C.them }}>{Math.round(wp * 100)}%</span>
              </div>
              <div style={{ height: 12, borderRadius: 6, background: "#FFECEC", overflow: "hidden", position: "relative" }}>
                <div style={{ height: "100%", width: `${wp * 100}%`, background: `linear-gradient(90deg, #2456c9, ${C.us})`, borderRadius: 6, transition: "width .8s cubic-bezier(.2,.9,.3,1)" }} />
                <div style={{ position: "absolute", left: "50%", top: 0, bottom: 0, width: 1.5, background: "rgba(255,255,255,.5)" }} />
              </div>
            </div>

            {(isDeuce || setPointUs || setPointThem) && (
              <div key={`${us}-${them}`} style={{ marginTop: 8, textAlign: "center", fontWeight: 900, fontSize: 14, animation: "comboPop .4s", color: isDeuce ? C.warn : setPointUs ? C.us : C.them }}>
                {isDeuce ? "⚡ デュース!2点差を先に取った方がセット獲得" :
                  setPointUs ? "🏆 セットポイント!あと1点で獲得" : "🛡 相手のセットポイント…踏ん張りどころ"}
              </div>
            )}

            {Math.abs(streakDisp) >= 2 && !isDeuce && !setPointUs && !setPointThem && (
              <div key={streakDisp} style={{ marginTop: 8, textAlign: "center", fontWeight: 900, fontSize: 15, color: streakDisp > 0 ? C.warn : C.them, animation: "comboPop .4s" }}>
                {streakDisp > 0 ? `🔥 ${streakDisp}連続得点中!ビッグウェーブ!` : `🚨 ${-streakDisp}連続失点中…`}
              </div>
            )}

            <div style={{ marginTop: 12 }}>
              <div style={{ display: "flex", justifyContent: "space-between", fontSize: 10, color: C.dim, marginBottom: 4 }}>
                <span>相手の流れ</span>
                <span style={{ fontFamily: "'Baloo 2'", fontSize: 14 }}>M = {m.toFixed(2)}</span>
                <span>自チームの流れ</span>
              </div>
              <div style={{ position: "relative", height: 26, borderRadius: 13, overflow: "hidden", background: `linear-gradient(90deg, ${C.them}, #E0D6EC 50%, ${C.us})` }}>
                <div style={{ position: "absolute", inset: 0, opacity: .25, background: "repeating-linear-gradient(115deg, transparent 0 14px, rgba(255,255,255,.5) 14px 28px)", animation: "marquee 1.4s linear infinite" }} />
                <div style={{ position: "absolute", left: "50%", top: 0, bottom: 0, width: 2, background: "rgba(255,255,255,.6)" }} />
                <div style={{ position: "absolute", top: 1, left: `calc(${pct}% - 12px)`, width: 24, height: 24, borderRadius: "50%", background: "#fff", border: `5px solid ${m < 0 ? C.them : C.us}`, transition: "left .6s cubic-bezier(.2,1.4,.3,1)", boxShadow: `0 0 14px ${m < 0 ? C.them : C.us}` }} />
              </div>
            </div>

            <div style={{ marginTop: 12 }}>
              <div style={{ display: "flex", justifyContent: "space-between", fontSize: 10, color: C.dim, marginBottom: 4 }}>
                <span>⏱ タイムアウトの警戒度</span>
                <span style={{ fontWeight: 900, color: threatColor }}>{judging ? "判定中…" : threatLabel}</span>
              </div>
              <div style={{ height: 8, borderRadius: 4, background: "#EEF2FA", overflow: "hidden" }}>
                <div style={{ height: "100%", width: `${threatPct}%`, background: threatColor, borderRadius: 4, transition: "width .6s, background .6s", animation: judging ? "pulse .8s infinite" : "none" }} />
              </div>
              {threat.factors.length > 0 && (
                <div style={{ marginTop: 6, display: "flex", flexWrap: "wrap", gap: 4 }}>
                  {threat.factors.map((f, i) => (
                    <span key={i} style={{ fontSize: 10, fontWeight: 700, padding: "3px 8px", borderRadius: 8, background: f.v >= 0 ? "rgba(255,74,61,.15)" : "rgba(70,214,140,.15)", color: f.v >= 0 ? "#ff8c84" : C.ok }}>
                      {f.v >= 0 ? "▲" : "▼"} {f.label}
                    </span>
                  ))}
                </div>
              )}
            </div>
          </div>

          {/* ===== 入力(スコアボード直下に配置: 最頻操作なのでスクロール不要に) ===== */}
          <div style={{ ...panel, minHeight: 240 }}>
            <div style={{ fontSize: 12, color: C.dim, marginBottom: 10, fontWeight: 800, display: "flex", justifyContent: "space-between" }}>
              <span>
                {step === 0 ? "① 結果は?" : step === 1 ? "② どんなプレー?" :
                  `③ ${targetTeamFor(pending) === "us" ? (pending.e === 1 ? "誰が決めた?" : "誰のエラー?") : (pending.e === 1 ? "相手の誰のエラー?" : "相手の誰にやられた?")}`}
              </span>
              <span style={{ display: "flex", gap: 4 }}>
                {[0, 1, 2].map(i => <span key={i} style={{ width: 18, height: 6, borderRadius: 3, background: i <= step ? C.warn : C.line, transition: "background .2s" }} />)}
              </span>
            </div>
            <div key={step} style={{ animation: "slideUp .22s ease-out" }}>
              {step === 0 && (
                <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 12 }}>
                  <button style={btn(`linear-gradient(160deg, ${C.us}, #2456c9)`, { padding: "44px 8px", fontSize: 27, fontWeight: 900, boxShadow: `0 6px 22px ${C.us}55` })} onPointerDown={press} onPointerUp={release} onPointerLeave={release} onClick={() => tap1(1)}>🙌<br />得点</button>
                  <button style={btn(`linear-gradient(160deg, ${C.them}, #c22a20)`, { padding: "44px 8px", fontSize: 27, fontWeight: 900, boxShadow: `0 6px 22px ${C.them}55` })} onPointerDown={press} onPointerUp={release} onPointerLeave={release} onClick={() => tap1(-1)}>😣<br />失点</button>
                </div>
              )}
              {step === 1 && (
                <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 10 }}>
                  {PLAYS[pending.e === 1 ? "win" : "lose"].map(p => (
                    <button key={p.id} style={btn(pending.e === 1 ? `linear-gradient(160deg, ${C.us}, #2456c9)` : `linear-gradient(160deg, ${C.them}, #c22a20)`)} onPointerDown={press} onPointerUp={release} onPointerLeave={release} onClick={() => tap2(p)}>
                      <span style={{ fontSize: 24 }}>{p.emoji}</span><br />{p.label}
                      <div style={{ fontSize: 11, opacity: .8, fontWeight: 600 }}>
                        {p.autoServer ? `🏐 ${serverOf(p.autoServer).name} を自動記録` : `インパクト ×${p.w.toFixed(1)}`}
                      </div>
                    </button>
                  ))}
                </div>
              )}
              {step === 2 && (<>
                <CourtSelect team={targetTeamFor(pending)} onPick={tap3} />
                <button style={{ marginTop: 8, background: "#EEF2FA", border: `1px solid ${C.line}`, color: C.dim, borderRadius: 12, padding: "11px 16px", width: "100%", cursor: "pointer", fontWeight: 800, fontSize: 13 }}
                  onPointerDown={press} onPointerUp={release} onPointerLeave={release}
                  onClick={() => commitRally(pending, { team: targetTeamFor(pending), idx: -1, unknown: true })}>
                  ✓ 選手は記録せず進む(不明)
                </button>
              </>)}
            </div>
            {step > 0 && (
              <button style={{ marginTop: 10, background: "none", border: `1px solid ${C.line}`, color: C.dim, borderRadius: 12, padding: "9px 16px", width: "100%", cursor: "pointer", fontWeight: 700 }}
                onClick={() => { if (step === 2) { setStep(1); setPending(p => ({ e: p.e })); } else { setStep(0); setPending({}); } }}>← 1つ戻る</button>
            )}
          </div>

          {/* ★ライブ実況ティッカー: 直前のプレーへの一言 */}
          {ticker && !setEnd && (
            <div key={ticker} style={{ display: "flex", gap: 8, alignItems: "center", background: "#FFFFFF", border: `1px solid ${C.line}`, borderRadius: 14, padding: "8px 12px", fontSize: 12, fontWeight: 800, color: C.txt, animation: "slideUp .25s", boxShadow: "0 4px 12px rgba(40,60,110,.05)" }}>
              <span style={{ fontSize: 14 }}>🎙</span>
              <span style={{ flex: 1, lineHeight: 1.5 }}>{ticker}</span>
            </div>
          )}

          {/* ★ベンチ操作: 手動タイムアウト(チーム別に記録→学習)と選手交代 */}
          {!setEnd && (
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 8 }}>
              <button onClick={manualTimeoutUs} disabled={timeoutsLeft <= 0}
                style={btn(timeoutsLeft > 0 ? "#FFF4DF" : C.surf, { fontSize: 12, padding: "11px 4px", border: `1px solid ${timeoutsLeft > 0 ? "#FFE2C9" : C.line}`, color: timeoutsLeft > 0 ? C.warnText : C.dim })}>
                ⏱ 自チームTO({timeoutsLeft})
              </button>
              <button onClick={manualTimeoutThem}
                style={btn("#FFECEC", { fontSize: 12, padding: "11px 4px", border: "1px solid #FFD9D9", color: C.them })}>
                ⏱ 相手TO
              </button>
              <button onClick={() => { setLibFlow(null); setSubbing(s => s ? null : {}); }}
                style={btn(subbing ? "#F0EBFF" : C.surf, { fontSize: 12, padding: "11px 4px", border: subbing ? "1px solid #B66EFF" : `1px solid ${C.line}`, color: subbing ? "#7B5BE0" : C.dim })}>
                🔄 選手交代
              </button>
              <button onClick={() => { setSubbing(null); setLibFlow(f => f ? null : {}); }}
                style={btn(libFlow ? "#FFF2DD" : C.surf, { fontSize: 12, padding: "11px 4px", border: libFlow ? `1px solid ${C.warn}` : `1px solid ${C.line}`, color: libFlow ? C.warnText : C.dim })}>
                🦺 リベロ{(libCover.us || libCover.them) ? " ●" : ""}
              </button>
            </div>
          )}

          {/* ★リベロ出入りフロー: 後衛守備(P5/P6)の実選手をリベロに差し替える。前衛ローテ時は自動で実選手に戻る */}
          {libFlow && !setEnd && (
            <div style={{ ...panel, border: `1px solid ${C.warn}66` }}>
              <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center", marginBottom: 10 }}>
                <span style={{ fontSize: 12, fontWeight: 800, color: C.warnText }}>
                  🦺 リベロ {libFlow.team && `— ${libFlow.team === "us" ? "自チーム" : "相手チーム"}`}
                </span>
                <button onClick={() => setLibFlow(null)} style={{ background: "none", border: "none", color: C.dim, cursor: "pointer", fontWeight: 800, fontSize: 13 }}>✕</button>
              </div>
              {!libFlow.team ? (
                <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 10 }}>
                  <button style={btn(`linear-gradient(160deg, ${C.us}, #2456c9)`, { padding: "14px 8px", fontSize: 14 })} onClick={() => setLibFlow({ team: "us" })}>🔵 自チーム</button>
                  <button style={btn(`linear-gradient(160deg, ${C.them}, #c22a20)`, { padding: "14px 8px", fontSize: 14 })} onClick={() => setLibFlow({ team: "them" })}>🔴 相手チーム</button>
                </div>
              ) : liberos[libFlow.team].length === 0 ? (
                <div style={{ fontSize: 11, color: C.dim, lineHeight: 1.7 }}>
                  このチームのリベロが未登録です。「⚙ ローテ」設定画面の下部でリベロを登録してください(最大2名)。
                </div>
              ) : (<>
                {libCover[libFlow.team] && (() => {
                  const cs = slotOfPos(libFlow.team, libCover[libFlow.team].pos);
                  const onCourt = liberoCanStand(libFlow.team, cs);
                  return (
                  <div style={{ display: "flex", alignItems: "center", justifyContent: "space-between", gap: 8, marginBottom: 10, padding: "8px 10px", borderRadius: 10, background: "#FFF6E6", border: `1px solid ${C.warn}44` }}>
                    <span style={{ fontSize: 11, fontWeight: 800, color: C.warnText }}>
                      🦺 {liberos[libFlow.team][libCover[libFlow.team].li]?.name || "リベロ"}
                      <span style={{ color: C.dim, fontWeight: 700 }}>{onCourt ? ` / 出場中(P${cs}の守備)` : ` / 一時退場中(担当者がP${cs}=${cs === 1 ? "サーブ" : "前衛"}のため)`}</span>
                    </span>
                    <button onClick={() => { setLibCover(c => ({ ...c, [libFlow.team]: null })); }}
                      style={{ background: "#fff", border: `1px solid ${C.line}`, color: C.them, borderRadius: 8, padding: "6px 12px", cursor: "pointer", fontWeight: 800, fontSize: 12, flexShrink: 0 }}>解除</button>
                  </div>
                  );
                })()}
                {libFlow.li == null ? (<>
                  <div style={{ fontSize: 11, color: C.dim, fontWeight: 700, marginBottom: 8 }}>① 出場するリベロを選ぶ</div>
                  <div style={{ display: "grid", gridTemplateColumns: liberos[libFlow.team].length > 1 ? "1fr 1fr" : "1fr", gap: 8 }}>
                    {liberos[libFlow.team].map((L, li) => (
                      <button key={li} onClick={() => setLibFlow(f => ({ ...f, li }))}
                        style={btn("linear-gradient(160deg, #6a4a1e, #4a3414)", { padding: "13px 8px", fontSize: 14 })}>🦺 {L.name || `リベロ${li + 1}`}</button>
                    ))}
                  </div>
                </>) : (<>
                  <div style={{ fontSize: 11, color: C.dim, fontWeight: 700, marginBottom: 8 }}>
                    ② 🦺 {liberos[libFlow.team][libFlow.li]?.name} と交代する後衛をタップ
                  </div>
                  <CourtSelect team={libFlow.team} onPick={(team, idx, _lib, slot) => {
                    if (!liberoCanStand(team, slot)) return; // 後衛(P1/P5/P6、P1は相手サーブ時)のみ
                    const pos = (rot[team] + slot - 1) % 6;
                    setLibCover(c => ({ ...c, [team]: { li: libFlow.li, pos } }));
                    setLibFlow(null);
                  }} pickSlot />
                  <div style={{ fontSize: 10, color: C.dim, marginTop: 6, lineHeight: 1.7 }}>
                    前衛へローテすると自動でコートを離れ、後衛に戻ると自動で入ります。自チームのサーブ時はP1の実選手がサーブし、相手サーブ時はP1もリベロが守ります。
                  </div>
                </>)}
              </>)}
            </div>
          )}

          {/* ★選手交代フロー(控え一覧から選択・交代枠カウント・再入場対応) */}
          {subbing && !setEnd && (() => {
            const tm = subbing.team;
            const left = tm ? MAX_SUBS - subsUsed[tm] : MAX_SUBS;
            // 再入場候補: 過去に交代で下がった選手で、今コートにいない人
            let reentry = [];
            if (tm) {
              const onCourt = new Set(lineup[tm]);
              reentry = [...new Set(log.filter(r => r.type === "sub" && r.team === tm).map(r => r.out))]
                .filter(i => !onCourt.has(i)).map(i => ({ idx: i, p: roster[tm][i] }));
            }
            return (
            <div style={{ ...panel, border: "1px solid #B66EFF55" }}>
              <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center", marginBottom: 10 }}>
                <span style={{ fontSize: 12, fontWeight: 800, color: "#B66EFF" }}>
                  🔄 選手交代 {tm && `— ${tm === "us" ? "自チーム" : "相手チーム"}`}
                  {tm && <span style={{ fontSize: 10, fontWeight: 900, marginLeft: 8, padding: "2px 8px", borderRadius: 8, background: left > 0 ? "#B66EFF22" : "#FFD9D9", color: left > 0 ? "#7B5BE0" : C.them }}>残り{left}回</span>}
                </span>
                <button onClick={() => setSubbing(null)} style={{ background: "none", border: "none", color: C.dim, cursor: "pointer", fontWeight: 800, fontSize: 13 }}>✕</button>
              </div>
              {!tm ? (
                <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 10 }}>
                  <button style={btn(`linear-gradient(160deg, ${C.us}, #2456c9)`, { padding: "14px 8px", fontSize: 14 })} onClick={() => setSubbing({ team: "us" })}>🔵 自チーム</button>
                  <button style={btn(`linear-gradient(160deg, ${C.them}, #c22a20)`, { padding: "14px 8px", fontSize: 14 })} onClick={() => setSubbing({ team: "them" })}>🔴 相手チーム</button>
                </div>
              ) : left <= 0 ? (
                <div style={{ fontSize: 11, color: C.them, fontWeight: 700, lineHeight: 1.7 }}>
                  このセットの交代枠({MAX_SUBS}回)を使い切りました。次のセットでリセットされます。
                </div>
              ) : subbing.out == null ? (<>
                <div style={{ fontSize: 11, color: C.dim, fontWeight: 700, marginBottom: 8 }}>① コートから下がる選手をタップ</div>
                <CourtSelect team={tm} onPick={(team, idx) => setSubbing(s => ({ ...s, out: idx }))} />
              </>) : (<>
                <div style={{ fontSize: 12, fontWeight: 700, marginBottom: 8 }}>
                  OUT: <span style={{ color: C.them }}>{pName(roster[tm][subbing.out])}</span>({roster[tm][subbing.out].pos}) → ② 入る選手を選ぶ
                </div>
                {bench[tm].filter(b => b.name?.trim()).length > 0 && (
                  <div style={{ marginBottom: 8 }}>
                    <div style={{ fontSize: 10, color: C.dim, fontWeight: 800, marginBottom: 4 }}>控えから</div>
                    <div style={{ display: "flex", flexWrap: "wrap", gap: 6 }}>
                      {bench[tm].map((b, bi) => b.name?.trim() && (
                        <button key={bi} onClick={() => confirmSub({ benchIdx: bi, name: b.name, no: b.no })}
                          style={{ background: "#B66EFF18", border: "1px solid #B66EFF55", color: "#5b3fb0", borderRadius: 10, padding: "9px 12px", cursor: "pointer", fontWeight: 800, fontSize: 13, fontFamily: "'M PLUS Rounded 1c', sans-serif" }}>
                          {pName(b)}
                        </button>
                      ))}
                    </div>
                  </div>
                )}
                {reentry.length > 0 && (
                  <div style={{ marginBottom: 8 }}>
                    <div style={{ fontSize: 10, color: C.dim, fontWeight: 800, marginBottom: 4 }}>↩ 元の選手を戻す(再入場)</div>
                    <div style={{ display: "flex", flexWrap: "wrap", gap: 6 }}>
                      {reentry.map(({ idx, p }) => (
                        <button key={idx} onClick={() => confirmSub({ backToIdx: idx, name: p.name, no: p.no })}
                          style={{ background: `${C.ok}15`, border: `1px solid ${C.ok}66`, color: "#17795a", borderRadius: 10, padding: "9px 12px", cursor: "pointer", fontWeight: 800, fontSize: 13, fontFamily: "'M PLUS Rounded 1c', sans-serif" }}>
                          ↩ {pName(p)}
                        </button>
                      ))}
                    </div>
                  </div>
                )}
                <div style={{ fontSize: 10, color: C.dim, fontWeight: 800, marginBottom: 4 }}>手入力で投入</div>
                <div style={{ display: "flex", gap: 6 }}>
                  <input value={subbing.manualNo || ""} inputMode="numeric" onChange={e => setSubbing(s => ({ ...s, manualNo: e.target.value.replace(/[^0-9]/g, "").slice(0, 2) }))} maxLength={2} placeholder="#"
                    style={{ width: 46, textAlign: "center", background: "#EEF2FA", border: `1px solid ${C.line}`, borderRadius: 10, color: C.txt, padding: "11px 4px", fontSize: 14, fontWeight: 800, fontFamily: "'Baloo 2'", outline: "none" }} />
                  <input value={subbing.manualName || ""} onChange={e => setSubbing(s => ({ ...s, manualName: e.target.value }))} maxLength={10} placeholder="名前"
                    style={{ flex: 1, minWidth: 0, background: "#EEF2FA", border: `1px solid ${C.line}`, borderRadius: 10, color: C.txt, padding: "11px 10px", fontSize: 14, fontWeight: 700, fontFamily: "'M PLUS Rounded 1c', sans-serif", outline: "none" }} />
                  {(() => { const ok = !!(subbing.manualName?.trim() || subbing.manualNo?.trim()); return (
                  <button onClick={() => confirmSub({ name: subbing.manualName, no: subbing.manualNo })} disabled={!ok}
                    style={btn(ok ? "linear-gradient(160deg, #1f5e40, #174530)" : "#9fb0c9", { width: 92, fontSize: 13, padding: "11px 6px", border: `1px solid ${ok ? C.ok : C.line}` })}>
                    ✓ 投入
                  </button>
                  ); })()}
                </div>
                <div style={{ fontSize: 10, color: C.dim, marginTop: 6 }}>ポジションは{roster[tm][subbing.out].pos}を引き継ぎます。交代後3本の得点率は学習センターに蓄積されます。</div>
              </>)}
            </div>
            );
          })()}

          {/* ★天気演出: 崩壊リスクが高まると画面に雨が降り、警報レベルでは雷が走る */}
          {forecast && forecast.risk >= 55 && (
            <div style={{ position: "fixed", inset: 0, pointerEvents: "none", zIndex: 30, overflow: "hidden" }}>
              <div style={{ position: "absolute", inset: 0, background: `rgba(30,40,70,${forecast.risk >= 78 ? 0.26 : 0.13})`, transition: "background 1s" }} />
              {Array.from({ length: 22 }, (_, i) => (
                <span key={i} style={{ position: "absolute", top: -40, left: `${(i * 47 + 13) % 100}%`, width: 2, height: forecast.risk >= 78 ? 26 : 16, borderRadius: 2, background: "rgba(150,180,240,.6)", animation: `rainFall ${(0.7 + (i % 5) * 0.13).toFixed(2)}s linear ${((i * 0.137) % 1).toFixed(2)}s infinite` }} />
              ))}
              {forecast.risk >= 78 && <div style={{ position: "absolute", inset: 0, background: "#fff", opacity: 0, animation: "lightning 4.5s infinite" }} />}
            </div>
          )}

          {/* ★AIコーチ(人格)+モメンタム予報: コーチの表情とセリフが流れで変わる。タップで詳細予報 */}
          {forecast && (() => {
            const big = forecast.risk >= 35 || forecast.trailing >= 2 || forecastOpen;
            const storm = forecast.risk >= 78;
            const coachRow = (
              <button key="coach" onClick={() => setForecastOpen(o => !o)}
                style={{ ...panel, padding: "10px 12px", display: "flex", alignItems: "center", gap: 10, width: "100%", cursor: "pointer", textAlign: "left", color: C.txt, fontFamily: "'M PLUS Rounded 1c', sans-serif", border: `1px solid ${forecast.level.c}44` }}>
                <span style={{ width: 44, height: 44, borderRadius: "50%", background: `${forecast.level.c}22`, display: "flex", alignItems: "center", justifyContent: "center", fontSize: 24, flexShrink: 0, animation: forecast.risk >= 60 ? "pulse 1.2s infinite" : "none" }}>{coach.face}</span>
                <span style={{ flex: 1, minWidth: 0 }}>
                  <span key={coach.line} style={{ display: "block", fontSize: 13, fontWeight: 800, lineHeight: 1.45, animation: "slideUp .25s" }}>{coach.line}</span>
                  <span style={{ display: "block", fontSize: 10, color: C.dim, fontWeight: 700, marginTop: 2 }}>連続失点の危険度: {forecast.level.t}</span>
                </span>
                <span style={{ textAlign: "center", flexShrink: 0 }}>
                  <span style={{ display: "block", fontSize: 20 }}>{forecast.level.i}</span>
                </span>
              </button>
            );
            if (!big) return coachRow;
            const cw = 300, ch = 86, padX = 10, padTop = 10;
            const N = cone.length - 1;
            const xs = i => padX + (i / N) * (cw - 2 * padX);
            const span = Math.max(3, Math.ceil(Math.max(...cone.flatMap(p => [Math.abs(p.p10), Math.abs(p.p90)]))));
            const ys = v => ch / 2 - (v / span) * (ch / 2 - padTop);
            const band = [...cone.map((p, i) => `${xs(i)},${ys(p.p90)}`), ...cone.map((p, i) => `${xs(i)},${ys(p.p10)}`).reverse()];
            const mid = cone.map((p, i) => `${i ? "L" : "M"}${xs(i)},${ys(p.p50)}`).join(" ");
            const end = cone[N];
            return (<>
              {coachRow}
              <div style={{ ...panel, border: `1px solid ${forecast.level.c}55`, animation: storm ? "siren 1.4s infinite" : "slideUp .25s" }}>
                <div style={{ display: "flex", alignItems: "center", gap: 12 }}>
                  <div style={{ flex: 1 }}>
                    <div style={{ display: "flex", alignItems: "baseline", gap: 8 }}>
                      <span style={{ fontSize: 13, fontWeight: 900 }}>🌦 連続失点の危険度</span>
                      <span style={{ fontSize: 12, fontWeight: 900, color: forecast.level.c }}>{forecast.level.t}</span>
                    </div>
                    <div style={{ fontSize: 10, color: C.dim, marginTop: 2 }}>
                      このまま失点が続きそうかの目安です。今の連続失点の本数と失点の内容から出しています(確率ではありません)。
                    </div>
                  </div>
                  {forecastOpen && forecast.risk < 35 && forecast.trailing < 2 && (
                    <button onClick={() => setForecastOpen(false)} title="折りたたむ"
                      style={{ background: "none", border: "none", color: C.dim, cursor: "pointer", fontSize: 16, fontWeight: 900, padding: 4 }}>▴</button>
                  )}
                </div>
                <div style={{ height: 8, borderRadius: 4, background: "#EEF2FA", overflow: "hidden", margin: "8px 0" }}>
                  <div style={{ height: "100%", width: `${forecast.risk}%`, background: forecast.level.c, borderRadius: 4, transition: "width .5s, background .5s" }} />
                </div>
                {forecast.trigger && (
                  <div style={{ fontSize: 11, fontWeight: 700, color: forecast.level.c, lineHeight: 1.6, marginBottom: 8 }}>
                    ⚡ {forecast.trigger}
                  </div>
                )}
                <div style={{ fontSize: 10, color: C.dim, fontWeight: 800, marginBottom: 2 }}>📡 着地点予測(次の{N}ラリーで点差はどこへ?)</div>
                <svg viewBox={`0 0 ${cw} ${ch}`} style={{ width: "100%" }}>
                  <line x1={padX} y1={ch / 2} x2={cw - padX} y2={ch / 2} stroke={C.line} strokeDasharray="3 3" />
                  <polygon points={band.join(" ")} fill={end.p50 >= 0 ? `${C.us}22` : `${C.them}22`} />
                  <path d={mid} fill="none" stroke={end.p50 >= 0 ? C.us : C.them} strokeWidth="2.5" strokeLinejoin="round" />
                  {cone.map((p, i) => <circle key={i} cx={xs(i)} cy={ys(p.p50)} r="2" fill={end.p50 >= 0 ? C.us : C.them} />)}
                  <text x={cw - padX} y={ys(end.p50) - 5} textAnchor="end" fontSize="11" fontFamily="'Baloo 2'" fontWeight="700" fill={end.p50 >= 0 ? C.us : C.them}>
                    {end.p50 >= 0 ? "+" : ""}{end.p50}
                  </text>
                </svg>
                <div style={{ fontSize: 10, color: C.dim, lineHeight: 1.6 }}>
                  このまま進むと{N}本後の点差は <b style={{ color: end.p50 >= 0 ? C.us : C.them }}>{end.p50 >= 0 ? "+" : ""}{end.p50}</b> 前後(楽観{end.p90 >= 0 ? "+" : ""}{end.p90}〜悲観{end.p10 >= 0 ? "+" : ""}{end.p10})。
                </div>
              </div>
            </>);
          })()}

          {/* ★鬼門ローテ事前警告 */}
          {weakRotNow && !setEnd && (
            <div style={{ background: "rgba(255,200,61,.1)", border: `1px solid ${C.warn}55`, borderRadius: 16, padding: "10px 14px", fontSize: 12, fontWeight: 700, color: C.warn, animation: "slideUp .3s" }}>
              ⚠ 鬼門のR{curRot + 1}に入りました(今日 {curRotStat.won}得点-{curRotStat.lost}失点)。
            </div>
          )}

          {verdict && !verdict.alert && (
            <div style={{ background: "#E4F7F0", border: "1px solid #BFEAD9", borderRadius: 18, padding: "12px 16px", animation: "slideUp .3s", fontSize: 13 }}>
              <div style={{ fontWeight: 900, color: C.ok, marginBottom: 4 }}>
                {verdict.offline ? "タイムアウト: まだ様子見" : "🤖 AI判定: タイムアウトはまだ様子見"}
              </div>
              <div style={{ color: C.dim, lineHeight: 1.6 }}>理由: {verdict.reason}</div>
              {verdict.advice && <div style={{ marginTop: 6, lineHeight: 1.7 }}>📣 声かけ案: {verdict.advice}</div>}
              {verdict.facts && <div style={{ marginTop: 6, lineHeight: 1.7 }}>{verdict.facts.map((f, i) => <div key={i}>・{f}</div>)}</div>}
            </div>
          )}

          {/* ===== 履歴 ===== */}
          <div style={panel}>
            <div style={{ display: "flex", justifyContent: "space-between", marginBottom: 8 }}>
              <span style={{ fontSize: 12, color: C.dim, fontWeight: 800 }}>ラリー履歴</span>
              <button onClick={undo} disabled={!log.length} style={{ background: "none", border: "none", color: log.length ? C.warn : C.line, fontWeight: 800, cursor: "pointer", fontSize: 12 }}>↩ 1つ戻す</button>
            </div>
            <div style={{ display: "flex", flexDirection: "column-reverse", gap: 6, maxHeight: 120, overflowY: "auto" }}>
              {!log.length && <div style={{ color: C.dim, fontSize: 13 }}>最初のラリーを記録して、流れを見える化しよう 🏐</div>}
              {log.map((r, i) => r.type === "timeout" ? (
                <div key={i} style={{ fontSize: 13, color: (r.team ?? "us") === "us" ? C.warn : C.them, fontWeight: 800 }}>
                  ⏱ タイムアウト({(r.team ?? "us") === "us" ? "自チーム" : "相手"})
                </div>
              ) : r.type === "sub" ? (
                <div key={i} style={{ fontSize: 13, color: "#B66EFF", fontWeight: 800 }}>
                  🔄 交代({r.team === "us" ? "自" : "相手"}): {pName(roster[r.team]?.[r.out])} → {pName(roster[r.team]?.[r.in])}
                </div>
              ) : (
                <div key={i} style={{ fontSize: 13, display: "flex", gap: 8 }}>
                  <span style={{ color: r.e === 1 ? C.us : C.them, fontWeight: 900 }}>{r.e === 1 ? "+" : "−"}</span>
                  <span>{r.play}</span><span style={{ color: C.dim }}>{labelOf(r.target)}</span>
                  <span style={{ marginLeft: "auto", color: C.dim, fontFamily: "'Baloo 2'" }}>{(r.w * r.e).toFixed(1)}</span>
                </div>
              ))}
            </div>
          </div>

          {allSets.length > 0 && (
            <button style={btn(C.surf, { color: C.txt, fontSize: 15, padding: "14px 8px" })} onClick={() => setMode("report")}>
              📊 ここまでの分析レポートを見る
            </button>
          )}
        </>) : (<>
          {/* ============ 分析レポート ============ */}
          <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center" }}>
            <div style={{ fontWeight: 900, fontSize: 18, minWidth: 0, overflow: "hidden", textOverflow: "ellipsis", whiteSpace: "nowrap" }}>📊 {reportView ? reportView.label : "試合分析レポート"}</div>
            {reportView
              ? <button style={{ background: "none", border: `1px solid ${C.line}`, color: C.dim, borderRadius: 10, padding: "6px 14px", cursor: "pointer", fontWeight: 700, fontSize: 12, flexShrink: 0 }} onClick={goHome}>← ホーム</button>
              : <button style={{ background: "none", border: `1px solid ${C.line}`, color: C.dim, borderRadius: 10, padding: "6px 14px", cursor: "pointer", fontWeight: 700, fontSize: 12, flexShrink: 0 }} onClick={() => setMode(rallies.length ? "game" : "setup")}>← 試合に戻る</button>}
          </div>

          <div style={{ ...panel, textAlign: "center" }}>
            <div style={{ fontSize: 12, color: C.dim, fontWeight: 800 }}>セットカウント</div>
            <div style={{ fontFamily: "'Baloo 2'", fontSize: 44, fontWeight: 700 }}>
              <span style={{ color: C.us }}>{setsWon.us}</span><span style={{ color: C.dim }}> - </span><span style={{ color: C.them }}>{setsWon.them}</span>
            </div>
          </div>

          {/* ★名場面カード(自動検出)+ シェア画像 */}
          {(() => {
            const hl = detectHighlights(allSets);
            return (
              <div style={{ ...panel, border: "1px solid #B66EFF44" }}>
                <div style={{ fontSize: 12, color: "#7B5BE0", fontWeight: 800, marginBottom: 10 }}>🎴 今日の名場面</div>
                {hl.length === 0 ? (
                  <div style={{ fontSize: 12, color: C.dim }}>大型連続得点・逆転・デュース制覇などが起きると、ここに名場面カードが並びます。</div>
                ) : (
                  <div style={{ display: "flex", flexWrap: "wrap", gap: 8 }}>
                    {hl.map((h, i) => (
                      <div key={i} style={{ background: "linear-gradient(135deg,#F0EBFF,#EAF1FF)", border: "1px solid #E0D8FF", borderRadius: 16, padding: "10px 14px", textAlign: "center", animation: "zoomIn .3s" }}>
                        <div style={{ fontSize: 24 }}>{h.e}</div>
                        <div style={{ fontSize: 12, fontWeight: 900, color: C.txt }}>{h.t}</div>
                        <div style={{ fontSize: 9, color: C.dim, fontWeight: 700 }}>{h.d}</div>
                      </div>
                    ))}
                  </div>
                )}
                <button style={btn("linear-gradient(160deg, #6C5CE7, #4C84FF)", { fontSize: 14, padding: "13px 8px", marginTop: 10 })} onClick={exportShareImage} disabled={allSets.length === 0}>
                  📸 試合サマリー画像を保存(チームに共有)
                </button>
              </div>
            );
          })()}

          {/* ★AI実況ハイライト */}
          <div style={{ ...panel, border: `1px solid ${C.warn}44` }}>
            <div style={{ fontSize: 12, color: C.warn, fontWeight: 800, marginBottom: 10 }}>🎙 {apiKey ? "AI実況ハイライト" : "試合の振り返り"}</div>
            {!story ? (
              <button style={btn(`linear-gradient(160deg, ${C.warn}, #e0a020)`, { color: "#1a1a1a", fontSize: 15, padding: "14px 8px" })} onClick={genStory} disabled={storyLoading || allSets.length === 0}>
                {storyLoading ? "🎙 作成中…" : apiKey ? "🎙 今日の試合をAI実況で振り返る" : "🎙 今日の試合を振り返る"}
              </button>
            ) : (
              <div style={{ animation: "slideUp .3s" }}>
                <div style={{ fontSize: 17, fontWeight: 900, marginBottom: 8, color: C.warn }}>『{story.headline}』</div>
                <div style={{ fontSize: 13, lineHeight: 2 }}>{story.story}</div>
              </div>
            )}
            {turningPoints.length > 0 && (<>
              <div style={{ fontSize: 11, fontWeight: 900, color: C.dim, margin: "12px 0 6px" }}>⚡ ターニングポイント(勝率変動 Top3)</div>
              {turningPoints.map((t, i) => (
                <div key={i} style={{ fontSize: 12, lineHeight: 1.8, display: "flex", gap: 6 }}>
                  <span style={{ fontFamily: "'Baloo 2'", color: C.warn }}>#{i + 1}</span>
                  <span>SET{allSets[t.si].setNo || t.si + 1}: {t.r.play}({labelOf(t.r.target)})</span>
                  <span style={{ marginLeft: "auto", fontFamily: "'Baloo 2'", color: t.r.wp > t.r.wpBefore ? C.us : C.them }}>
                    {Math.round(t.r.wpBefore * 100)}%→{Math.round(t.r.wp * 100)}%
                  </span>
                </div>
              ))}
            </>)}
          </div>

          {/* ★コート・ヒートマップ */}
          <div style={panel}>
            <div style={{ fontSize: 12, color: C.dim, fontWeight: 800, marginBottom: 4 }}>🗺 失点ヒートマップ(どこからやられているか)</div>
            <CourtHeatmap />
            <div style={{ fontSize: 10, color: C.dim }}>円が大きく濃いほど失点が多い。次のセットのブロック・レシーブ配置の根拠に。</div>
          </div>

          <div style={panel}>
            <div style={{ fontSize: 12, color: C.dim, fontWeight: 800, marginBottom: 8 }}>モメンタム(青実線)と勝率(黄点線)の推移</div>
            {allSets.length === 0 ? (
              <div style={{ fontSize: 12, color: C.dim }}>まだ記録がありません。</div>
            ) : allSets.map((s, i) => <SetChart key={i} s={s} label={`SET ${s.setNo || i + 1}`} />)}
            <div style={{ fontSize: 10, color: C.dim }}>🟡T = 自チームTO / 🔴T = 相手TO / 🔴○ = 警告を無視した地点</div>
          </div>

          <div style={panel}>
            <div style={{ fontSize: 12, color: C.dim, fontWeight: 800, marginBottom: 10 }}>🔄 自チームのローテーション別 得失点</div>
            {rotStats.every(s => s.won + s.lost === 0) ? (
              <div style={{ fontSize: 12, color: C.dim }}>まだ記録がありません。</div>
            ) : (<>
              <div style={{ display: "grid", gridTemplateColumns: "repeat(6, 1fr)", gap: 6 }}>
                {rotStats.map((s, i) => {
                  const total = s.won + s.lost;
                  const isWorst = worstRot && worstRot.i === i;
                  return (
                    <div key={i} style={{ background: "#EEF2FA", borderRadius: 10, padding: "8px 2px", textAlign: "center", border: isWorst ? `1px solid ${C.them}` : "1px solid transparent" }}>
                      <div style={{ fontSize: 10, fontWeight: 900, color: isWorst ? C.them : C.dim }}>R{i + 1}{isWorst && "⚠"}</div>
                      <div style={{ fontFamily: "'Baloo 2'", fontSize: 14 }}>
                        <span style={{ color: C.us }}>{s.won}</span><span style={{ color: C.dim, fontSize: 10 }}>-</span><span style={{ color: C.them }}>{s.lost}</span>
                      </div>
                      <div style={{ height: 4, borderRadius: 2, background: C.line, marginTop: 4, overflow: "hidden" }}>
                        {total > 0 && <div style={{ width: `${(s.won / total) * 100}%`, height: "100%", background: C.us }} />}
                      </div>
                    </div>
                  );
                })}
              </div>
              <div style={{ fontSize: 10, color: C.dim, marginTop: 8 }}>
                R1=初期ローテ。{worstRot && <>⚠<b style={{ color: C.them }}>R{worstRot.i + 1}</b>が最も失点が込むローテです。試合中はこのローテ突入時に自動で警告が出ます。</>}
              </div>
            </>)}
          </div>

          <div style={panel}>
            <div style={{ fontSize: 12, color: C.dim, fontWeight: 800, marginBottom: 10 }}>🧍 選手単位の分析</div>
            {topLoss.length > 0 && (<>
              <div style={{ fontSize: 11, fontWeight: 900, color: C.them, marginBottom: 6 }}>⚠ 失点元ランキング</div>
              {topLoss.map(([k, v]) => {
                const t = keyToTarget(k);
                const max = topLoss[0][1];
                return (
                  <div key={k} style={{ display: "flex", alignItems: "center", gap: 8, marginBottom: 6, fontSize: 12 }}>
                    <span style={{ width: 110, fontWeight: 700, color: t.team === "us" ? C.us : C.them }}>{labelOf(t)}</span>
                    <div style={{ flex: 1, height: 10, background: "#EEF2FA", borderRadius: 5, overflow: "hidden" }}>
                      <div style={{ width: `${(v / max) * 100}%`, height: "100%", background: t.team === "us" ? C.us : C.them, borderRadius: 5 }} />
                    </div>
                    <span style={{ fontFamily: "'Baloo 2'", width: 30, textAlign: "right" }}>{v}本</span>
                  </div>
                );
              })}
            </>)}
            {topWin.length > 0 && (<>
              <div style={{ fontSize: 11, fontWeight: 900, color: C.us, margin: "10px 0 6px" }}>🌟 得点源(エース)</div>
              <div style={{ fontSize: 12, lineHeight: 1.8 }}>
                {topWin.map(([k, v]) => `${labelOf(keyToTarget(k))} ${v}点`).join(" / ")}
              </div>
            </>)}
            {topLoss.length === 0 && topWin.length === 0 && <div style={{ fontSize: 12, color: C.dim }}>まだ記録がありません。</div>}
          </div>

          <div style={panel}>
            <div style={{ fontSize: 12, color: C.dim, fontWeight: 800, marginBottom: 10 }}>🔬 タイムアウト判定の検証データ(自動収集)</div>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 10, textAlign: "center" }}>
              <div style={{ background: "#EEF2FA", borderRadius: 14, padding: 12 }}>
                <div style={{ fontFamily: "'Baloo 2'", fontSize: 30, color: C.warn }}>{toRate !== null ? `${Math.round(toRate * 100)}%` : "—"}</div>
                <div style={{ fontSize: 10, color: C.dim, lineHeight: 1.5 }}>TO実施後の<br />直後3ラリー得点率</div>
              </div>
              <div style={{ background: "#EEF2FA", borderRadius: 14, padding: 12 }}>
                <div style={{ fontFamily: "'Baloo 2'", fontSize: 30, color: C.them }}>{igRate !== null ? `${Math.round(igRate * 100)}%` : "—"}</div>
                <div style={{ fontSize: 10, color: C.dim, lineHeight: 1.5 }}>警告無視後の<br />直後3ラリー得点率</div>
              </div>
            </div>
            <div style={{ marginTop: 10, fontSize: 12, lineHeight: 1.7, color: C.dim }}>
              判定回数: <b style={{ color: C.txt }}>{verdictsAll.length}</b>回(警告 {alertVerdicts.length} / 温存 {verdictsAll.length - alertVerdicts.length})
              {alertVerdicts.length > 0 && <> / 警告の妥当率: <b style={{ color: C.txt }}>{correctAlerts}/{alertVerdicts.length}</b></>}
            </div>
            {/* ★研究用エクスポート */}
            <button style={{ ...btn(C.surf, { color: C.txt, fontSize: 13, padding: "12px 8px", marginTop: 10 }) }} onClick={exportData} disabled={allSets.length === 0}>
              💾 試合データをエクスポート(JSON / 研究・統計分析用)
            </button>
          </div>

          <div style={panel}>
            <div style={{ fontSize: 12, color: C.dim, fontWeight: 800, marginBottom: 10 }}>⚙️ チーム適応: W_t 補正の提案</div>
            {calib.length === 0 ? (
              <div style={{ fontSize: 12, color: C.dim }}>失点ラッシュに偏るプレー種類は検出されていません(データを蓄積してください)。</div>
            ) : calib.map((c, i) => (
              <div key={i} style={{ background: "#EEF2FA", borderRadius: 14, padding: 12, marginBottom: 8, fontSize: 13 }}>
                <div style={{ fontWeight: 800 }}>{c.play}: W = {c.current.toFixed(1)} → <span style={{ color: C.warn }}>{c.suggested.toFixed(1)}</span> に引き上げ推奨</div>
                <div style={{ fontSize: 11, color: C.dim, marginTop: 4 }}>{c.note} — このチームの連続失点の引き金になっています</div>
              </div>
            ))}
          </div>

          <div style={panel}>
            <div style={{ fontSize: 12, color: C.dim, fontWeight: 800, marginBottom: 10 }}>🎯 失点の弱点パターン(プレー種別)</div>
            {topLossPlay.length > 0 ? (
              <div style={{ fontSize: 13, lineHeight: 1.8 }}>
                失点内訳: {topLossPlay.map(([k, v]) => `${k} ${v}本`).join(" / ")}
              </div>
            ) : (
              <div style={{ fontSize: 12, color: C.dim }}>失点データがまだありません。</div>
            )}
            {/* ▼ AI練習メニュー生成: 一旦停止(研究の主軸=試合中のTO判断支援の外で、生成内容が汎用的なため)。
                 復活時はこのコメントを外すだけ。practiceMenu/genMenu等のロジックは下部に温存。
            {!menu ? (
              <button style={btn(`linear-gradient(160deg, ${C.us}, #2456c9)`, { fontSize: 15, padding: "14px 8px" })} onClick={genMenu} disabled={menuLoading}>
                {menuLoading ? "🤖 AIがメニュー作成中…" : "🤖 AIに練習メニューを作らせる"}
              </button>
            ) : menu.map((d, i) => (
              <div key={i} style={{ background: "#EEF2FA", borderRadius: 14, padding: 12, marginBottom: 8, fontSize: 13, animation: "slideUp .3s" }}>
                <div style={{ fontWeight: 800 }}>{i + 1}. {d.title} <span style={{ color: C.warn, fontFamily: "'Baloo 2'" }}>{d.mins}分</span></div>
                <div style={{ fontSize: 12, color: C.dim, marginTop: 4, lineHeight: 1.6 }}>{d.desc}</div>
              </div>
            ))}
            */}
          </div>

          <div style={{ fontSize: 11, color: C.ok, fontWeight: 800, textAlign: "center" }}>
            🧠 試合終了時のデータは学習センターに自動保存されています
          </div>
          <button style={btn(C.surf, { color: C.txt, fontSize: 15, padding: "14px 8px" })} onClick={goHome}>
            🏠 ホームに戻る(記録をリセットして次の試合へ)
          </button>
        </>)}

        {/* ===== セット終了画面 ===== */}
        {setEnd && (
          <div style={{
            position: "fixed", inset: 0, zIndex: 55, display: "flex", alignItems: "center", justifyContent: "center", padding: 24,
            background: setEnd.winner === "us" ? "rgba(13,30,60,.96)" : "rgba(40,14,16,.96)",
          }}>
            <div style={{ width: "100%", maxWidth: 400, textAlign: "center", animation: "zoomIn .4s cubic-bezier(.2,1.4,.3,1)" }}>
              <div style={{ fontSize: 56 }}>{setEnd.winner === "us" ? "🏆" : "😤"}</div>
              <div style={{ fontFamily: "'Baloo 2'", fontSize: 30, fontWeight: 700, letterSpacing: 2, color: setEnd.winner === "us" ? C.us : C.them }}>
                SET {setNo} {setEnd.winner === "us" ? "WON!" : "LOST"}
              </div>
              <div style={{ fontFamily: "'Baloo 2'", fontSize: 64, fontWeight: 700, margin: "4px 0" }}>
                <span style={{ color: C.us }}>{us}</span><span style={{ color: C.dim }}> - </span><span style={{ color: C.them }}>{them}</span>
              </div>
              <div style={{ fontSize: 14, fontWeight: 800, color: C.dim, marginBottom: 18 }}>
                {setEnd.winner === "us"
                  ? (us > setTarget ? "デュースを制した!この粘りが本物の力 💪" : "セット獲得!この流れを次に繋げよう")
                  : (them > setTarget ? "デュースの末に惜敗…次は取り切ろう" : "切り替えよう。データは次のセットの武器になる")}
                <br />
                <span style={{ fontFamily: "'Baloo 2'", fontSize: 13 }}>セットカウント {setsWon.us + (setEnd.winner === "us" ? 1 : 0)} - {setsWon.them + (setEnd.winner === "them" ? 1 : 0)}</span>
              </div>
              <button style={btn(`linear-gradient(160deg, ${C.us}, #2456c9)`, { fontSize: 19, fontWeight: 900, marginBottom: 10 })}
                onPointerDown={press} onPointerUp={release} onPointerLeave={release} onClick={nextSet}>
                ▶ 次のセットへ(ローテ設定 → SET {setNo + 1})
              </button>
              <button style={btn(C.surf, { color: C.txt, fontSize: 15, padding: "14px 8px", marginBottom: 10 })} onClick={finishMatch}>
                📊 試合終了 → 分析レポート
              </button>
              <button style={{ background: "none", border: "none", color: C.dim, cursor: "pointer", fontSize: 12, fontWeight: 700 }} onClick={undoFromSetEnd}>
                ↩ 入力ミス?最後の1本を取り消す
              </button>
            </div>
          </div>
        )}

        {/* ===== アラート ===== */}
        {alert && (
          <div style={{ position: "fixed", inset: 0, background: "rgba(10,15,30,.93)", display: "flex", alignItems: "center", justifyContent: "center", padding: 24, zIndex: 50 }}>
            <div style={{ width: "100%", maxWidth: 400, background: "#FFFFFF", border: `2px solid ${C.them}`, borderRadius: 26, padding: 26, textAlign: "center", animation: "siren 1.1s infinite, slideUp .3s" }}>
              <div style={{ fontSize: 38, animation: "pulse 1s infinite" }}>🚨</div>
              <div style={{ fontSize: 20, fontWeight: 900, color: C.them, marginTop: 4 }}>{alert.offline ? "" : "AI判定: "}今がタイムアウトの取り時!</div>
              {/* 緊急度の星はClaudeが判定した時だけ(内蔵の判定では常に同じ値で意味がない) */}
              {!alert.offline && <div style={{ display: "flex", justifyContent: "center", gap: 2, marginTop: 6 }}>
                {[1, 2, 3, 4, 5].map(i => <span key={i} style={{ fontSize: 16, opacity: i <= (alert.urgency || 3) ? 1 : .25 }}>⭐</span>)}
              </div>}
              <div style={{ fontSize: 13, color: C.dim, marginTop: 6, fontWeight: 700 }}>理由: {alert.reason}</div>
              <div style={{ margin: "14px 0", padding: 16, background: "#EEF2FA", borderRadius: 16, fontSize: 15, lineHeight: 1.8, textAlign: "left" }}>{alert.advice ? <>📣 {alert.advice}</> : alert.facts?.map((f, i) => <div key={i} style={{ paddingLeft: "1em", textIndent: "-1em" }}>・{f}</div>)}</div>
              <button style={btn(C.warn, { color: "#1a1a1a", fontSize: 21, fontWeight: 900, boxShadow: `0 6px 24px ${C.warn}66` })} onPointerDown={press} onPointerUp={release} onPointerLeave={release} onClick={takeTimeout}>
                ⏱ タイムアウトを取る!(残{timeoutsLeft})
              </button>
              <button style={{ marginTop: 10, background: "none", border: "none", color: C.dim, cursor: "pointer", fontSize: 13, fontWeight: 700 }} onClick={dismiss}>様子を見る(温存する)</button>
            </div>
          </div>
        )}

        {/* ===== タイムアウト30秒 ===== */}
        {timeout_ && (
          <div style={{ position: "fixed", inset: 0, zIndex: 60, textAlign: "center", padding: 28, display: "flex", flexDirection: "column", alignItems: "center", justifyContent: "center", background: `linear-gradient(180deg, ${C.warn}, #f0a818)`, color: "#1a1a1a" }}>
            <div style={{ fontWeight: 900, letterSpacing: 6, fontSize: 18 }}>TIMEOUT</div>
            <div style={{ position: "relative", width: 200, height: 200, margin: "12px 0" }}>
              <svg width="200" height="200" style={{ transform: "rotate(-90deg)" }}>
                <circle cx="100" cy="100" r={ringR} fill="none" stroke="rgba(0,0,0,.15)" strokeWidth="12" />
                <circle cx="100" cy="100" r={ringR} fill="none" stroke="#1a1a1a" strokeWidth="12" strokeLinecap="round" strokeDasharray={ringC} strokeDashoffset={ringC * (1 - timeout_.sec / 30)} style={{ transition: "stroke-dashoffset 1s linear" }} />
              </svg>
              <div style={{ position: "absolute", inset: 0, display: "flex", alignItems: "center", justifyContent: "center", fontFamily: "'Baloo 2'", fontSize: 72, fontWeight: 700 }}>{timeout_.sec}</div>
            </div>
            <div style={{ background: "rgba(0,0,0,.14)", borderRadius: 18, padding: 20, fontSize: 18, fontWeight: 800, lineHeight: 1.9, maxWidth: 380, textAlign: "left" }}>{timeout_.advice ? <>📣 {timeout_.advice}</> : timeout_.facts?.map((f, i) => <div key={i} style={{ paddingLeft: "1em", textIndent: "-1em" }}>・{f}</div>)}</div>
            <button style={{ marginTop: 26, background: "#1a1a1a", color: "#fff", border: "none", borderRadius: 16, padding: "14px 40px", fontSize: 16, fontWeight: 800, cursor: "pointer" }} onClick={() => setTimeoutS(null)}>試合に戻る →</button>
          </div>
        )}

        {/* ===== 学習データの詳細閲覧 ===== */}
        {viewEntry && (() => {
          const e = viewEntry;
          const ros = e.roster;
          const lab = t => { const p = ros?.[t.team]?.[t.idx]; return p ? `${t.team === "them" ? "相手" : ""}${p.pos}・${pName(p)}` : `${t.team === "them" ? "相手" : "自"}選手`; };
          const allR = (e.sets || []).flatMap(s => (s.log || []).filter(r => r.type === "rally"));
          const tos = (e.sets || []).flatMap(s => (s.log || []).filter(r => r.type === "timeout")).length;
          const subs = (e.sets || []).flatMap(s => (s.log || []).filter(r => r.type === "sub")).length;
          const winBy = {}, lossBy = {};
          allR.forEach(r => { const k = `${r.target.team}-${r.target.idx}`; if (r.e === 1 && r.target.team === "us") winBy[k] = (winBy[k] || 0) + 1; if (r.e === -1) lossBy[k] = (lossBy[k] || 0) + 1; });
          const k2t = k => { const [team, idx] = k.split("-"); return { team, idx: +idx }; };
          const topWinE = Object.entries(winBy).sort((a, b) => b[1] - a[1]).slice(0, 3);
          const topLossE = Object.entries(lossBy).sort((a, b) => b[1] - a[1]).slice(0, 3);
          const setsWonUs = (e.sets || []).filter(s => s.winner === "us").length;
          const setsWonThem = (e.sets || []).filter(s => s.winner === "them").length;
          return (
            <div style={{ position: "fixed", inset: 0, background: "rgba(20,28,50,.55)", zIndex: 58, display: "flex", alignItems: "flex-end", justifyContent: "center" }} onClick={() => setViewEntry(null)}>
              <div onClick={ev => ev.stopPropagation()} style={{ width: "100%", maxWidth: 430, maxHeight: "90vh", overflowY: "auto", background: "linear-gradient(180deg,#EEF3FC,#F6F8FD)", borderRadius: "26px 26px 0 0", padding: 18, display: "flex", flexDirection: "column", gap: 12 }}>
                <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center" }}>
                  <div style={{ minWidth: 0 }}>
                    <div style={{ display: "flex", alignItems: "center", gap: 8 }}>
                      <span style={{ fontSize: 9, fontWeight: 900, padding: "3px 8px", borderRadius: 8, background: e.source === "own" ? `${C.us}22` : "#B66EFF22", color: e.source === "own" ? C.us : "#7B5BE0" }}>{e.source === "own" ? "自チーム" : "外部"}</span>
                      <span style={{ fontSize: 16, fontWeight: 900, color: C.txt, overflow: "hidden", textOverflow: "ellipsis", whiteSpace: "nowrap" }}>{e.label}</span>
                    </div>
                    <div style={{ fontSize: 11, color: C.dim, fontWeight: 700, marginTop: 3 }}>
                      {e.savedAt ? new Date(e.savedAt).toLocaleString("ja-JP", { year: "numeric", month: "numeric", day: "numeric", hour: "2-digit", minute: "2-digit" }) : ""}
                    </div>
                  </div>
                  <button onClick={() => setViewEntry(null)} aria-label="閉じる" style={{ background: "#fff", border: `1px solid ${C.line}`, color: C.dim, borderRadius: 12, padding: "6px 12px", cursor: "pointer", fontWeight: 800, fontSize: 14, flexShrink: 0 }}>✕</button>
                </div>

                <div style={{ ...panel, textAlign: "center" }}>
                  <div style={{ fontSize: 11, color: C.dim, fontWeight: 800 }}>セットカウント</div>
                  <div style={{ fontFamily: "'Baloo 2'", fontSize: 36, fontWeight: 800 }}>
                    <span style={{ color: C.us }}>{setsWonUs}</span><span style={{ color: C.dim }}> - </span><span style={{ color: C.them }}>{setsWonThem}</span>
                  </div>
                  <div style={{ display: "flex", justifyContent: "center", gap: 14, fontSize: 11, color: C.dim, fontWeight: 700, marginTop: 4 }}>
                    <span>🏐 {allR.length}ラリー</span><span>⏱ TO {tos}</span><span>🔄 交代 {subs}</span>
                  </div>
                </div>

                <div style={panel}>
                  <div style={{ fontSize: 12, color: C.dim, fontWeight: 800, marginBottom: 8 }}>📈 セット別の流れ(モメンタム/勝率)</div>
                  {(e.sets || []).map((s, i) => <SetChart key={i} s={s} label={`SET ${s.setNo || i + 1}`} />)}
                </div>

                {(topWinE.length > 0 || topLossE.length > 0) && (
                  <div style={panel}>
                    <div style={{ fontSize: 12, color: C.dim, fontWeight: 800, marginBottom: 8 }}>🧍 選手別</div>
                    {topWinE.length > 0 && (
                      <div style={{ fontSize: 12, lineHeight: 1.9 }}>
                        <b style={{ color: C.us }}>🌟 得点源:</b> {topWinE.map(([k, v]) => `${lab(k2t(k))} ${v}点`).join(" / ")}
                      </div>
                    )}
                    {topLossE.length > 0 && (
                      <div style={{ fontSize: 12, lineHeight: 1.9 }}>
                        <b style={{ color: C.them }}>⚠ 失点元:</b> {topLossE.map(([k, v]) => `${lab(k2t(k))} ${v}本`).join(" / ")}
                      </div>
                    )}
                  </div>
                )}

                {ros?.us && (
                  <div style={panel}>
                    <div style={{ fontSize: 12, color: C.dim, fontWeight: 800, marginBottom: 8 }}>👥 出場選手({e.source === "own" ? "自チーム" : "注目チーム"})</div>
                    <div style={{ display: "flex", flexWrap: "wrap", gap: 6 }}>
                      {ros.us.map((p, i) => (
                        <span key={i} style={{ fontSize: 11, fontWeight: 700, padding: "4px 10px", borderRadius: 10, background: C.surf, color: C.txt }}>
                          <span style={{ color: posColor(p.pos), fontWeight: 900 }}>{p.pos}</span> {pName(p)}
                        </span>
                      ))}
                    </div>
                  </div>
                )}
                <button style={btn(`linear-gradient(160deg, ${C.us}, #2456c9)`, { fontSize: 14, padding: "13px 8px" })} onClick={() => openSavedReport(e)}>
                  📊 詳細レポートを見る(名場面・ヒートマップ・ローテ分析ほか)
                </button>
                <button style={btn(C.surf, { color: C.txt, fontSize: 13, padding: "12px 8px" })} onClick={() => setViewEntry(null)}>閉じる</button>
              </div>
            </div>
          );
        })()}
      </div>
    </div>
  );
}
