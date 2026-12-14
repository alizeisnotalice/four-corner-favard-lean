import Favard.Basic

/-!
# Closed intervals from the order witnesses

The row numbers below start at 1 in each data file (excluding headers), before
filtering and sorting. The generated lists contain the original integer endpoint
parameters, plus the indicated certificate metadata. This verifies coverage and
the stored numerical thresholds only. It does not prove that the spatial tests
succeed or that a rate estimate holds on any row.
-/

namespace Favard.Cover

structure Pt where
  num : ℕ
  den : ℕ

noncomputable def Pt.val (p : Pt) : ℝ := (p.num : ℝ) / p.den

def Pt.before (p q : Pt) : Bool :=
  decide (0 < p.den ∧ 0 < q.den ∧ p.num * q.den ≤ q.num * p.den)

theorem Pt.before_sound {p q : Pt} (h : p.before q = true) : p.val ≤ q.val := by
  obtain ⟨hp, hq, hle⟩ := of_decide_eq_true h
  exact (div_le_div_iff₀ (by exact_mod_cast hp : 0 < (p.den : ℝ))
      (by exact_mod_cast hq : 0 < (q.den : ℝ))).2 (by exact_mod_cast hle)

inductive Row where
  | continuous (index n a b : ℕ)
  | dual (index p R a b : ℕ)
  | refined (index gap p R a rho : ℕ)
  | flat (index R a b eps : ℕ)

def Row.ends : Row → Pt × Pt
  | .continuous _ n a b => (⟨a, 12*n⟩, ⟨b, 12*n⟩)
  | .dual _ _ R a b => (⟨a, R⟩, ⟨b, R⟩)
  | .refined _ _ _ R a _ => (⟨a, R⟩, ⟨a+1, R⟩)
  | .flat _ R a b _ => (⟨3*R-2*b, 2*R⟩, ⟨3*R-2*a, 2*R⟩)

def Row.metadata : Row → Prop
  | .continuous _ _ _ _ => True
  | .dual _ p _ _ _ => p = 2
  | .refined _ g p _ _ y =>
    (g = 1 ∧ p = 5 ∧ y ≤ 230000) ∨ ((g = 2 ∨ g = 3) ∧ p = 17 ∧ y ≤ 119100)
  | .flat _ R a b e => (e = 330 ∨ e = 1800) ∧ a < b ∧ 2*b ≤ 3*R

instance (r : Row) : Decidable r.metadata := by
  cases r <;> unfold Row.metadata <;> infer_instance

def Row.On (r : Row) (u : ℝ) : Prop :=
  r.ends.1.val ≤ u ∧ u ≤ r.ends.2.val

/-- For flat rows, the stored endpoints use distance from 3/2. -/
theorem flat_on {i R a b e : ℕ} {u : ℝ} (hR : 0 < R)
    (hm : (Row.flat i R a b e).metadata) :
    (Row.flat i R a b e).On u ↔ (a : ℝ) / R ≤ 3/2 - u ∧ 3/2 - u ≤ (b : ℝ) / R := by
  obtain ⟨_, hab, hb⟩ := hm
  have ha : 2*a ≤ 3*R := by omega
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  simp only [Row.On, Row.ends, Pt.val, Nat.cast_sub hb, Nat.cast_sub ha,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity),
    div_le_iff₀ hr, le_div_iff₀ hr]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-- Walk through overlapping rows, retaining the right endpoint reached so far. -/
def chain (start stop : Pt) : List Row → Bool
  | [] => false
  | r :: rs => r.ends.1.before start &&
      (stop.before r.ends.2 || chain r.ends.2 stop rs)

def Covers (rows : List Row) (u : ℝ) : Prop := ∃ r ∈ rows, r.On u

theorem chain_sound {rows : List Row} {start stop : Pt} {u : ℝ}
    (h : chain start stop rows = true) (hl : start.val ≤ u) (hr : u ≤ stop.val) :
    Covers rows u := by
  induction rows generalizing start with
  | nil => simp [chain] at h
  | cons r rs ih =>
    rw [chain, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases le_total u r.ends.2.val with hu | hu
    · exact ⟨r, List.mem_cons_self, (Pt.before_sound h.1).trans hl, hu⟩
    · rcases h.2 with he | hc
      · exact ⟨r, List.mem_cons_self, (Pt.before_sound h.1).trans hl,
          hr.trans (Pt.before_sound he)⟩
      · obtain ⟨s, hs, hsu⟩ := ih hc hu
        exact ⟨s, List.mem_cons_of_mem _ hs, hsu⟩

def enclosed (l h : Pt) (rows : List Row) : Bool :=
  rows.all fun r => decide r.metadata && l.before r.ends.1 &&
    r.ends.1.before r.ends.2 && r.ends.2.before h

theorem enclosed_sound {l h : Pt} {rows : List Row} {r : Row}
    (hc : enclosed l h rows = true) (hr : r ∈ rows) :
    r.metadata ∧ 0 < r.ends.1.den ∧ l.val ≤ r.ends.1.val ∧
      r.ends.1.val ≤ r.ends.2.val ∧ r.ends.2.val ≤ h.val := by
  have hv := List.all_eq_true.mp hc r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hm, hl⟩, he⟩, hh⟩ := hv
  exact ⟨hm, (of_decide_eq_true he).1, Pt.before_sound hl,
    Pt.before_sound he, Pt.before_sound hh⟩

-- BEGIN GENERATED ROWS
-- File hashes (SHA-256) before extracting the integer columns.
-- range_templates.json.gz 841fb8c36f5dd874eedb4fa1be104037e1729e61ac62ef16f44401f11296729a
-- dual_templates.json.gz 7d8423ba2e0046f23e0e4a0066e73c394494d55401b52ab7dc6cd72ca4628947
-- refined_moments.tsv 6984a91e8d49903339cb212f65528b26a5b5031e948aeeb8e1069718d908b0d5
-- flat_cover.tsv 3e1ba8d6c7e73a29f29d451b31590ffbc7e57454ff9d649aa95367fffad5ff49

def firstRows : List Row := [
  .continuous 1 120 1440 1692,
  .continuous 2 120 1692 1704,
  .continuous 3 120 1704 1716,
  .continuous 6 240 3432 3444,
  .continuous 22 480 6888 6900,
  .continuous 62 480 6900 6904,
  .continuous 63 480 6904 6908,
  .dual 209 2 1440 1727 1728,
  .dual 210 2 1440 1728 1729,
  .continuous 64 480 6916 6920,
  .continuous 65 480 6920 6924,
  .continuous 23 480 6924 6936,
  .continuous 7 240 3468 3480,
  .continuous 4 120 1740 1752,
  .continuous 8 240 3504 3516,
  .continuous 9 240 3516 3528,
  .continuous 5 120 1764 1776,
  .continuous 10 240 3552 3564,
  .continuous 24 480 7128 7140,
  .continuous 25 480 7140 7152,
  .continuous 122 720 10728 10734,
  .continuous 66 480 7156 7160,
  .continuous 67 480 7160 7164,
  .continuous 26 480 7164 7176,
  .continuous 11 240 3588 3600,
  .continuous 12 240 3600 3612,
  .continuous 13 240 3612 3624,
  .continuous 27 480 7248 7260,
  .continuous 28 480 7260 7272,
  .dual 211 2 1440 1818 1819,
  .dual 212 2 1440 1819 1820,
  .continuous 68 480 7280 7284,
  .continuous 29 480 7284 7296,
  .continuous 30 480 7296 7308,
  .continuous 69 480 7308 7312,
  .dual 213 2 1440 1828 1829,
  .dual 214 2 1440 1829 1830,
  .dual 215 2 1440 1830 1831,
  .continuous 123 720 10986 10992,
  .continuous 70 480 7328 7332,
  .continuous 124 720 10998 11004,
  .dual 216 2 1440 1834 1835,
  .dual 217 2 1440 1835 1836,
  .dual 218 2 1440 1836 1837,
  .continuous 125 720 11022 11028,
  .continuous 126 720 11028 11034,
  .dual 219 2 1440 1839 1840,
  .dual 220 2 1440 1840 1841,
  .dual 221 2 1440 1841 1842,
  .dual 222 2 1440 1842 1843,
  .dual 223 2 1440 1843 1844,
  .dual 224 2 1440 1844 1845,
  .dual 281 2 2880 3690 3691,
  .dual 282 2 2880 3691 3692,
  .dual 283 2 2880 3692 3693,
  .dual 325 2 5760 7386 7387,
  .dual 326 2 5760 7387 7388,
  .dual 327 2 5760 7388 7389,
  .dual 328 2 5760 7389 7390,
  .dual 329 2 5760 7390 7391,
  .dual 330 2 5760 7391 7392,
  .dual 331 2 5760 7392 7393,
  .dual 332 2 5760 7393 7394,
  .dual 333 2 5760 7394 7395,
  .dual 334 2 5760 7395 7396,
  .dual 335 2 5760 7396 7397,
  .dual 336 2 5760 7397 7398,
  .dual 337 2 5760 7398 7399,
  .dual 412 2 11520 14798 14799,
  .dual 413 2 11520 14799 14800,
  .dual 414 2 11520 14800 14801,
  .dual 415 2 11520 14801 14802,
  .dual 452 2 23040 29604 29605,
  .dual 453 2 23040 29605 29606,
  .dual 454 2 23040 29606 29607,
  .dual 455 2 23040 29607 29608,
  .dual 456 2 23040 29608 29609,
  .dual 457 2 23040 29609 29610,
  .dual 458 2 23040 29610 29611,
  .dual 459 2 23040 29611 29612,
  .dual 460 2 23040 29612 29613,
  .dual 461 2 23040 29613 29614,
  .dual 462 2 23040 29614 29615,
  .dual 463 2 23040 29615 29616,
  .dual 516 2 46080 59232 59233,
  .dual 517 2 46080 59233 59234,
  .dual 568 2 92160 118468 118469,
  .dual 569 2 92160 118469 118470,
  .dual 570 2 92160 118470 118471,
  .dual 571 2 92160 118471 118472]

def gapOneRows : List Row := [
  .refined 1 1 5 46080 59236 227747,
  .refined 2 1 5 46080 59237 228067,
  .refined 3 1 5 46080 59238 228357,
  .refined 4 1 5 46080 59239 228600,
  .refined 5 1 5 46080 59240 228812,
  .refined 6 1 5 46080 59241 228991,
  .refined 7 1 5 46080 59242 229121,
  .refined 8 1 5 46080 59243 229223,
  .refined 9 1 5 46080 59244 229291,
  .refined 10 1 5 46080 59245 229298,
  .refined 11 1 5 46080 59246 229283,
  .refined 12 1 5 46080 59247 229241,
  .refined 13 1 5 46080 59248 229143,
  .refined 14 1 5 46080 59249 229009,
  .refined 15 1 5 46080 59250 228852,
  .refined 16 1 5 46080 59251 228655,
  .refined 17 1 5 46080 59252 228421,
  .refined 18 1 5 46080 59253 228165,
  .refined 19 1 5 46080 59254 227884,
  .refined 20 1 5 46080 59255 227580]

def middleRows : List Row := [
  .dual 572 2 92160 118511 118512,
  .dual 573 2 92160 118512 118513,
  .dual 574 2 92160 118513 118514,
  .dual 518 2 46080 59257 59258,
  .dual 519 2 46080 59258 59259,
  .dual 520 2 46080 59259 59260,
  .dual 464 2 23040 29630 29631,
  .dual 465 2 23040 29631 29632,
  .dual 466 2 23040 29632 29633,
  .dual 467 2 23040 29633 29634,
  .dual 468 2 23040 29634 29635,
  .dual 469 2 23040 29635 29636,
  .dual 470 2 23040 29636 29637,
  .dual 471 2 23040 29637 29638,
  .dual 472 2 23040 29638 29639,
  .dual 473 2 23040 29639 29640,
  .dual 474 2 23040 29640 29641,
  .dual 475 2 23040 29641 29642,
  .dual 416 2 11520 14821 14822,
  .dual 417 2 11520 14822 14823,
  .dual 418 2 11520 14823 14824,
  .dual 419 2 11520 14824 14825,
  .dual 420 2 11520 14825 14826,
  .dual 338 2 5760 7413 7414,
  .dual 339 2 5760 7414 7415,
  .dual 340 2 5760 7415 7416,
  .dual 341 2 5760 7416 7417,
  .dual 342 2 5760 7417 7418,
  .dual 343 2 5760 7418 7419,
  .dual 344 2 5760 7419 7420,
  .dual 345 2 5760 7420 7421,
  .dual 346 2 5760 7421 7422,
  .dual 347 2 5760 7422 7423,
  .dual 348 2 5760 7423 7424,
  .dual 349 2 5760 7424 7425,
  .dual 350 2 5760 7425 7426,
  .dual 351 2 5760 7426 7427,
  .dual 352 2 5760 7427 7428,
  .dual 284 2 2880 3714 3715,
  .dual 285 2 2880 3715 3716,
  .dual 286 2 2880 3716 3717,
  .dual 287 2 2880 3717 3718,
  .dual 225 2 1440 1859 1860,
  .dual 226 2 1440 1860 1861,
  .dual 227 2 1440 1861 1862,
  .dual 228 2 1440 1862 1863,
  .dual 229 2 1440 1863 1864,
  .continuous 127 720 11184 11190,
  .continuous 128 720 11190 11196,
  .dual 230 2 1440 1866 1867,
  .dual 231 2 1440 1867 1868,
  .dual 232 2 1440 1868 1869,
  .dual 233 2 1440 1869 1870,
  .continuous 129 720 11220 11226,
  .dual 234 2 1440 1871 1872,
  .dual 235 2 1440 1872 1873,
  .dual 236 2 1440 1873 1874,
  .dual 237 2 1440 1874 1875,
  .dual 238 2 1440 1875 1876,
  .continuous 71 480 7504 7508,
  .continuous 72 480 7508 7512,
  .continuous 31 480 7512 7524,
  .continuous 32 480 7524 7536,
  .continuous 33 480 7536 7548,
  .continuous 73 480 7548 7552,
  .continuous 74 480 7552 7556,
  .continuous 75 480 7556 7560,
  .continuous 34 480 7560 7572,
  .continuous 35 480 7572 7584,
  .continuous 36 480 7584 7596,
  .continuous 37 480 7596 7608,
  .continuous 38 480 7608 7620,
  .continuous 39 480 7620 7632,
  .continuous 76 480 7632 7636,
  .continuous 77 480 7636 7640,
  .continuous 78 480 7640 7644,
  .continuous 79 480 7644 7648,
  .continuous 80 480 7648 7652,
  .continuous 81 480 7652 7656,
  .continuous 82 480 7656 7660,
  .continuous 83 480 7660 7664,
  .continuous 130 720 11496 11502,
  .continuous 131 720 11502 11508,
  .dual 239 2 1440 1918 1919,
  .dual 288 2 2880 3838 3839,
  .dual 289 2 2880 3839 3840,
  .dual 240 2 1440 1920 1921,
  .dual 241 2 1440 1921 1922,
  .continuous 132 720 11532 11538,
  .dual 242 2 1440 1923 1924,
  .continuous 133 720 11544 11550,
  .continuous 84 480 7700 7704,
  .continuous 85 480 7704 7708,
  .continuous 86 480 7708 7712,
  .continuous 87 480 7712 7716,
  .continuous 88 480 7716 7720,
  .continuous 89 480 7720 7724,
  .dual 243 2 1440 1931 1932,
  .dual 244 2 1440 1932 1933,
  .continuous 134 720 11598 11604,
  .dual 245 2 1440 1934 1935,
  .dual 246 2 1440 1935 1936,
  .dual 247 2 1440 1936 1937,
  .dual 248 2 1440 1937 1938,
  .dual 249 2 1440 1938 1939,
  .continuous 90 480 7756 7760,
  .continuous 91 480 7760 7764,
  .continuous 92 480 7764 7768,
  .continuous 93 480 7768 7772,
  .dual 250 2 1440 1943 1944,
  .dual 251 2 1440 1944 1945,
  .continuous 94 480 7780 7784,
  .continuous 95 480 7784 7788,
  .continuous 40 480 7788 7800,
  .continuous 41 480 7800 7812,
  .continuous 42 480 7812 7824,
  .continuous 43 480 7824 7836,
  .continuous 44 480 7836 7848,
  .continuous 96 480 7848 7852,
  .dual 252 2 1440 1963 1964,
  .dual 253 2 1440 1964 1965,
  .continuous 45 480 7860 7872,
  .continuous 14 240 3936 3948,
  .continuous 46 480 7896 7908,
  .continuous 47 480 7908 7920,
  .continuous 48 480 7920 7932,
  .continuous 49 480 7932 7944,
  .continuous 15 240 3972 3984,
  .continuous 16 240 3984 3996,
  .continuous 17 240 3996 4008,
  .continuous 50 480 8016 8028,
  .continuous 51 480 8028 8040,
  .continuous 52 480 8040 8052,
  .continuous 97 480 8052 8056,
  .continuous 98 480 8056 8060,
  .dual 254 2 1440 2015 2016,
  .dual 255 2 1440 2016 2017,
  .continuous 99 480 8068 8072,
  .continuous 100 480 8072 8076,
  .continuous 53 480 8076 8088,
  .continuous 54 480 8088 8100,
  .continuous 55 480 8100 8112,
  .continuous 56 480 8112 8124,
  .continuous 101 480 8124 8128,
  .dual 256 2 1440 2032 2033,
  .dual 257 2 1440 2033 2034,
  .continuous 57 480 8136 8148,
  .continuous 102 480 8148 8152,
  .continuous 103 480 8152 8156,
  .dual 258 2 1440 2039 2040,
  .dual 259 2 1440 2040 2041,
  .continuous 104 480 8164 8168,
  .continuous 105 480 8168 8172,
  .continuous 58 480 8172 8184,
  .continuous 18 240 4092 4104,
  .continuous 19 240 4104 4116,
  .continuous 20 240 4116 4128,
  .continuous 21 240 4128 4140,
  .continuous 59 480 8280 8292,
  .continuous 60 480 8292 8304,
  .continuous 61 480 8304 8316,
  .continuous 106 480 8316 8320,
  .continuous 107 480 8320 8324,
  .continuous 108 480 8324 8328,
  .continuous 109 480 8328 8332,
  .continuous 110 480 8332 8336,
  .dual 260 2 1440 2084 2085,
  .dual 261 2 1440 2085 2086,
  .dual 290 2 2880 4172 4173,
  .dual 291 2 2880 4173 4174,
  .dual 292 2 2880 4174 4175,
  .dual 293 2 2880 4175 4176,
  .dual 294 2 2880 4176 4177,
  .dual 295 2 2880 4177 4178,
  .dual 353 2 5760 8356 8357,
  .dual 354 2 5760 8357 8358,
  .dual 355 2 5760 8358 8359,
  .dual 356 2 5760 8359 8360,
  .dual 357 2 5760 8360 8361,
  .dual 358 2 5760 8361 8362,
  .dual 359 2 5760 8362 8363,
  .dual 360 2 5760 8363 8364,
  .dual 361 2 5760 8364 8365,
  .dual 362 2 5760 8365 8366,
  .dual 363 2 5760 8366 8367,
  .dual 364 2 5760 8367 8368,
  .dual 296 2 2880 4184 4185,
  .dual 365 2 5760 8370 8371,
  .dual 366 2 5760 8371 8372,
  .dual 367 2 5760 8372 8373,
  .dual 368 2 5760 8373 8374,
  .dual 369 2 5760 8374 8375,
  .dual 370 2 5760 8375 8376,
  .dual 371 2 5760 8376 8377,
  .dual 372 2 5760 8377 8378,
  .dual 373 2 5760 8378 8379,
  .dual 374 2 5760 8379 8380,
  .dual 297 2 2880 4190 4191,
  .dual 298 2 2880 4191 4192,
  .dual 299 2 2880 4192 4193,
  .dual 300 2 2880 4193 4194,
  .dual 301 2 2880 4194 4195,
  .dual 302 2 2880 4195 4196,
  .dual 303 2 2880 4196 4197,
  .dual 304 2 2880 4197 4198,
  .dual 262 2 1440 2099 2100,
  .dual 263 2 1440 2100 2101,
  .dual 264 2 1440 2101 2102,
  .dual 265 2 1440 2102 2103,
  .dual 266 2 1440 2103 2104,
  .dual 305 2 2880 4208 4209,
  .dual 306 2 2880 4209 4210,
  .dual 307 2 2880 4210 4211,
  .dual 308 2 2880 4211 4212,
  .dual 309 2 2880 4212 4213,
  .dual 310 2 2880 4213 4214,
  .dual 311 2 2880 4214 4215,
  .dual 312 2 2880 4215 4216,
  .dual 313 2 2880 4216 4217,
  .dual 314 2 2880 4217 4218,
  .dual 315 2 2880 4218 4219,
  .dual 316 2 2880 4219 4220,
  .dual 317 2 2880 4220 4221,
  .dual 318 2 2880 4221 4222,
  .dual 267 2 1440 2111 2112,
  .dual 268 2 1440 2112 2113,
  .dual 269 2 1440 2113 2114,
  .dual 270 2 1440 2114 2115,
  .dual 271 2 1440 2115 2116,
  .continuous 111 480 8464 8468,
  .continuous 112 480 8468 8472,
  .continuous 113 480 8472 8476,
  .continuous 114 480 8476 8480,
  .continuous 115 480 8480 8484,
  .continuous 116 480 8484 8488,
  .continuous 135 720 12732 12738,
  .continuous 136 720 12738 12744,
  .dual 272 2 1440 2124 2125,
  .dual 273 2 1440 2125 2126,
  .dual 274 2 1440 2126 2127,
  .dual 275 2 1440 2127 2128,
  .dual 276 2 1440 2128 2129,
  .dual 277 2 1440 2129 2130,
  .dual 278 2 1440 2130 2131,
  .dual 279 2 1440 2131 2132,
  .dual 280 2 1440 2132 2133,
  .continuous 117 480 8532 8536,
  .continuous 118 480 8536 8540,
  .continuous 119 480 8540 8544,
  .continuous 120 480 8544 8548,
  .continuous 121 480 8548 8552,
  .dual 319 2 2880 4276 4277,
  .dual 320 2 2880 4277 4278,
  .dual 321 2 2880 4278 4279,
  .dual 322 2 2880 4279 4280,
  .dual 323 2 2880 4280 4281,
  .dual 324 2 2880 4281 4282,
  .dual 375 2 5760 8564 8565,
  .dual 376 2 5760 8565 8566,
  .dual 377 2 5760 8566 8567,
  .dual 378 2 5760 8567 8568,
  .dual 421 2 11520 17136 17137,
  .dual 422 2 11520 17137 17138,
  .dual 423 2 11520 17138 17139,
  .dual 424 2 11520 17139 17140,
  .dual 425 2 11520 17140 17141,
  .dual 426 2 11520 17141 17142,
  .dual 476 2 23040 34284 34285,
  .dual 477 2 23040 34285 34286,
  .dual 478 2 23040 34286 34287,
  .dual 521 2 46080 68574 68575,
  .dual 522 2 46080 68575 68576,
  .dual 523 2 46080 68576 68577,
  .dual 524 2 46080 68577 68578,
  .dual 525 2 46080 68578 68579,
  .dual 526 2 46080 68579 68580,
  .dual 527 2 46080 68580 68581,
  .dual 528 2 46080 68581 68582,
  .dual 529 2 46080 68582 68583,
  .dual 530 2 46080 68583 68584,
  .dual 531 2 46080 68584 68585,
  .dual 532 2 46080 68585 68586,
  .dual 479 2 23040 34293 34294,
  .dual 480 2 23040 34294 34295,
  .dual 481 2 23040 34295 34296,
  .dual 482 2 23040 34296 34297,
  .dual 483 2 23040 34297 34298,
  .dual 484 2 23040 34298 34299,
  .dual 485 2 23040 34299 34300,
  .dual 427 2 11520 17150 17151,
  .dual 428 2 11520 17151 17152,
  .dual 429 2 11520 17152 17153,
  .dual 430 2 11520 17153 17154,
  .dual 431 2 11520 17154 17155,
  .dual 432 2 11520 17155 17156,
  .dual 379 2 5760 8578 8579,
  .dual 380 2 5760 8579 8580,
  .dual 381 2 5760 8580 8581,
  .dual 382 2 5760 8581 8582,
  .dual 383 2 5760 8582 8583,
  .dual 384 2 5760 8583 8584,
  .dual 385 2 5760 8584 8585,
  .dual 433 2 11520 17170 17171,
  .dual 434 2 11520 17171 17172,
  .dual 435 2 11520 17172 17173,
  .dual 436 2 11520 17173 17174,
  .dual 437 2 11520 17174 17175,
  .dual 438 2 11520 17175 17176,
  .dual 439 2 11520 17176 17177,
  .dual 440 2 11520 17177 17178,
  .dual 441 2 11520 17178 17179,
  .dual 442 2 11520 17179 17180,
  .dual 443 2 11520 17180 17181,
  .dual 444 2 11520 17181 17182,
  .dual 445 2 11520 17182 17183,
  .dual 446 2 11520 17183 17184,
  .dual 386 2 5760 8592 8593,
  .dual 387 2 5760 8593 8594,
  .dual 388 2 5760 8594 8595,
  .dual 389 2 5760 8595 8596,
  .dual 390 2 5760 8596 8597,
  .dual 391 2 5760 8597 8598,
  .dual 392 2 5760 8598 8599,
  .dual 393 2 5760 8599 8600,
  .dual 394 2 5760 8600 8601,
  .dual 395 2 5760 8601 8602,
  .dual 396 2 5760 8602 8603,
  .dual 397 2 5760 8603 8604,
  .dual 398 2 5760 8604 8605,
  .dual 399 2 5760 8605 8606,
  .dual 400 2 5760 8606 8607,
  .dual 401 2 5760 8607 8608,
  .dual 402 2 5760 8608 8609,
  .dual 403 2 5760 8609 8610,
  .dual 404 2 5760 8610 8611,
  .dual 405 2 5760 8611 8612,
  .dual 406 2 5760 8612 8613,
  .dual 407 2 5760 8613 8614,
  .dual 408 2 5760 8614 8615,
  .dual 409 2 5760 8615 8616,
  .dual 410 2 5760 8616 8617,
  .dual 411 2 5760 8617 8618,
  .dual 447 2 11520 17236 17237,
  .dual 448 2 11520 17237 17238,
  .dual 449 2 11520 17238 17239,
  .dual 450 2 11520 17239 17240,
  .dual 451 2 11520 17240 17241,
  .dual 486 2 23040 34482 34483,
  .dual 487 2 23040 34483 34484,
  .dual 488 2 23040 34484 34485,
  .dual 489 2 23040 34485 34486,
  .dual 490 2 23040 34486 34487,
  .dual 491 2 23040 34487 34488,
  .dual 492 2 23040 34488 34489,
  .dual 533 2 46080 68978 68979,
  .dual 534 2 46080 68979 68980,
  .dual 535 2 46080 68980 68981,
  .dual 575 2 92160 137962 137963,
  .dual 576 2 92160 137963 137964,
  .dual 577 2 92160 137964 137965,
  .dual 578 2 92160 137965 137966,
  .dual 579 2 92160 137966 137967]

def gapTwoRows : List Row := [
  .refined 21 2 17 92160 137967 117115,
  .refined 22 2 17 92160 137968 117513,
  .refined 23 2 17 92160 137969 117701,
  .refined 24 2 17 92160 137970 117744,
  .refined 25 2 17 92160 137971 117643,
  .refined 26 2 17 92160 137972 117419,
  .refined 27 2 17 92160 137973 117099,
  .refined 28 2 17 92160 137974 116739,
  .refined 29 2 17 92160 137975 116374,
  .refined 30 2 17 92160 137976 116055,
  .refined 31 2 17 92160 137977 115809,
  .refined 32 2 17 92160 137978 115621,
  .refined 33 2 17 92160 137979 115486]

def thirdRows : List Row := [
  .dual 580 2 92160 137980 137981,
  .dual 581 2 92160 137981 137982,
  .dual 582 2 92160 137982 137983,
  .dual 583 2 92160 137983 137984,
  .dual 584 2 92160 137984 137985,
  .dual 585 2 92160 137985 137986,
  .dual 536 2 46080 68993 68994,
  .dual 537 2 46080 68994 68995,
  .dual 538 2 46080 68995 68996,
  .dual 493 2 23040 34498 34499,
  .dual 494 2 23040 34499 34500,
  .dual 495 2 23040 34500 34501,
  .dual 496 2 23040 34501 34502,
  .dual 497 2 23040 34502 34503,
  .dual 498 2 23040 34503 34504,
  .dual 539 2 46080 69008 69009,
  .dual 540 2 46080 69009 69010,
  .dual 541 2 46080 69010 69011,
  .dual 542 2 46080 69011 69012,
  .dual 543 2 46080 69012 69013,
  .dual 544 2 46080 69013 69014,
  .dual 586 2 92160 138028 138029,
  .dual 587 2 92160 138029 138030,
  .dual 588 2 92160 138030 138031,
  .dual 589 2 92160 138031 138032,
  .dual 590 2 92160 138032 138033,
  .dual 591 2 92160 138033 138034,
  .dual 592 2 92160 138034 138035,
  .dual 593 2 92160 138035 138036,
  .dual 594 2 92160 138036 138037,
  .dual 595 2 92160 138037 138038,
  .dual 545 2 46080 69019 69020,
  .dual 546 2 46080 69020 69021,
  .dual 547 2 46080 69021 69022,
  .dual 548 2 46080 69022 69023,
  .dual 549 2 46080 69023 69024,
  .dual 499 2 23040 34512 34513,
  .dual 500 2 23040 34513 34514,
  .dual 501 2 23040 34514 34515,
  .dual 502 2 23040 34515 34516,
  .dual 503 2 23040 34516 34517,
  .dual 504 2 23040 34517 34518,
  .dual 505 2 23040 34518 34519,
  .dual 506 2 23040 34519 34520,
  .dual 507 2 23040 34520 34521,
  .dual 508 2 23040 34521 34522,
  .dual 509 2 23040 34522 34523,
  .dual 510 2 23040 34523 34524,
  .dual 550 2 46080 69048 69049,
  .dual 551 2 46080 69049 69050,
  .dual 552 2 46080 69050 69051,
  .dual 553 2 46080 69051 69052,
  .dual 554 2 46080 69052 69053,
  .dual 555 2 46080 69053 69054,
  .dual 556 2 46080 69054 69055,
  .dual 557 2 46080 69055 69056,
  .dual 558 2 46080 69056 69057,
  .dual 559 2 46080 69057 69058,
  .dual 560 2 46080 69058 69059,
  .dual 561 2 46080 69059 69060,
  .dual 562 2 46080 69060 69061,
  .dual 563 2 46080 69061 69062,
  .dual 511 2 23040 34531 34532,
  .dual 512 2 23040 34532 34533,
  .dual 513 2 23040 34533 34534,
  .dual 514 2 23040 34534 34535,
  .dual 515 2 23040 34535 34536,
  .dual 564 2 46080 69072 69073,
  .dual 565 2 46080 69073 69074,
  .dual 566 2 46080 69074 69075,
  .dual 567 2 46080 69075 69076,
  .dual 596 2 92160 138152 138153,
  .dual 597 2 92160 138153 138154,
  .dual 598 2 92160 138154 138155]

def gapThreeRows : List Row := [
  .refined 34 3 17 368640 552620 108819,
  .refined 35 3 17 368640 552621 109010,
  .refined 36 3 17 368640 552622 109165,
  .refined 37 3 17 368640 552623 109272,
  .refined 38 3 17 368640 552624 109270,
  .refined 39 3 17 368640 552625 109181,
  .refined 40 3 17 368640 552626 109075,
  .refined 41 3 17 368640 552627 108965,
  .refined 42 3 17 368640 552628 108865,
  .refined 43 3 17 368640 552629 108778,
  .refined 44 3 17 368640 552630 108720,
  .refined 45 3 17 368640 552631 108691,
  .refined 46 3 17 368640 552632 108719,
  .refined 47 3 17 368640 552633 108791,
  .refined 48 3 17 368640 552634 108877,
  .refined 49 3 17 368640 552635 108963,
  .refined 50 3 17 368640 552636 109038,
  .refined 51 3 17 368640 552637 109092,
  .refined 52 3 17 368640 552638 109117,
  .refined 53 3 17 368640 552639 109104,
  .refined 54 3 17 368640 552640 109016,
  .refined 55 3 17 368640 552641 108875,
  .refined 56 3 17 368640 552642 108735,
  .refined 57 3 17 368640 552643 108605,
  .refined 58 3 17 368640 552644 108490,
  .refined 59 3 17 368640 552645 108393,
  .refined 60 3 17 368640 552646 108315,
  .refined 61 3 17 368640 552647 108263,
  .refined 62 3 17 368640 552648 108256,
  .refined 63 3 17 368640 552649 108289,
  .refined 64 3 17 368640 552650 108344,
  .refined 65 3 17 368640 552651 108424,
  .refined 66 3 17 368640 552652 108517,
  .refined 67 3 17 368640 552653 108617,
  .refined 68 3 17 368640 552654 108719,
  .refined 69 3 17 368640 552655 108818,
  .refined 70 3 17 368640 552656 108892,
  .refined 71 3 17 368640 552657 108934,
  .refined 72 3 17 368640 552658 108971,
  .refined 73 3 17 368640 552659 109011,
  .refined 74 3 17 368640 552660 109057,
  .refined 75 3 17 368640 552661 109117,
  .refined 76 3 17 368640 552662 109203,
  .refined 77 3 17 368640 552663 109317,
  .refined 78 3 17 368640 552664 109484,
  .refined 79 3 17 368640 552665 109719,
  .refined 80 3 17 368640 552666 109997,
  .refined 81 3 17 368640 552667 110313,
  .refined 82 3 17 368640 552668 110667,
  .refined 83 3 17 368640 552669 111063,
  .refined 84 3 17 368640 552670 111492,
  .refined 85 3 17 368640 552671 111943,
  .refined 86 3 17 368640 552672 112349,
  .refined 87 3 17 368640 552673 112674,
  .refined 88 3 17 368640 552674 112955,
  .refined 89 3 17 368640 552675 113194,
  .refined 90 3 17 368640 552676 113391,
  .refined 91 3 17 368640 552677 113558,
  .refined 92 3 17 368640 552678 113709,
  .refined 93 3 17 368640 552679 113877,
  .refined 94 3 17 368640 552680 114114,
  .refined 95 3 17 368640 552681 114449,
  .refined 96 3 17 368640 552682 114849,
  .refined 97 3 17 368640 552683 115328,
  .refined 98 3 17 368640 552684 115852,
  .refined 99 3 17 368640 552685 116429,
  .refined 100 3 17 368640 552686 117029,
  .refined 101 3 17 368640 552687 117616,
  .refined 102 3 17 368640 552688 118048,
  .refined 103 3 17 368640 552689 118275,
  .refined 104 3 17 368640 552690 118313,
  .refined 105 3 17 368640 552691 118165,
  .refined 106 3 17 368640 552692 117913,
  .refined 107 3 17 368640 552693 117580,
  .refined 108 3 17 368640 552694 117199,
  .refined 109 3 17 368640 552695 116813,
  .refined 110 3 17 368640 552696 116478,
  .refined 111 3 17 368640 552697 116225,
  .refined 112 3 17 368640 552698 116039,
  .refined 113 3 17 368640 552699 115917,
  .refined 114 3 17 368640 552700 115833,
  .refined 115 3 17 368640 552701 115780,
  .refined 116 3 17 368640 552702 115751,
  .refined 117 3 17 368640 552703 115713,
  .refined 118 3 17 368640 552704 115604,
  .refined 119 3 17 368640 552705 115380,
  .refined 120 3 17 368640 552706 115092,
  .refined 121 3 17 368640 552707 114735,
  .refined 122 3 17 368640 552708 114318,
  .refined 123 3 17 368640 552709 113863,
  .refined 124 3 17 368640 552710 113412,
  .refined 125 3 17 368640 552711 112979,
  .refined 126 3 17 368640 552712 112593,
  .refined 127 3 17 368640 552713 112283,
  .refined 128 3 17 368640 552714 112038,
  .refined 129 3 17 368640 552715 111854,
  .refined 130 3 17 368640 552716 111719,
  .refined 131 3 17 368640 552717 111627,
  .refined 132 3 17 368640 552718 111581,
  .refined 133 3 17 368640 552719 111572,
  .refined 134 3 17 368640 552720 111592,
  .refined 135 3 17 368640 552721 111612,
  .refined 136 3 17 368640 552722 111623,
  .refined 137 3 17 368640 552723 111618,
  .refined 138 3 17 368640 552724 111587,
  .refined 139 3 17 368640 552725 111530,
  .refined 140 3 17 368640 552726 111459,
  .refined 141 3 17 368640 552727 111388,
  .refined 142 3 17 368640 552728 111329,
  .refined 143 3 17 368640 552729 111309,
  .refined 144 3 17 368640 552730 111327,
  .refined 145 3 17 368640 552731 111393,
  .refined 146 3 17 368640 552732 111500,
  .refined 147 3 17 368640 552733 111654,
  .refined 148 3 17 368640 552734 111860,
  .refined 149 3 17 368640 552735 112122,
  .refined 150 3 17 368640 552736 112454,
  .refined 151 3 17 368640 552737 112820,
  .refined 152 3 17 368640 552738 113192,
  .refined 153 3 17 368640 552739 113549,
  .refined 154 3 17 368640 552740 113857,
  .refined 155 3 17 368640 552741 114112,
  .refined 156 3 17 368640 552742 114307,
  .refined 157 3 17 368640 552743 114441,
  .refined 158 3 17 368640 552744 114488,
  .refined 159 3 17 368640 552745 114502,
  .refined 160 3 17 368640 552746 114517,
  .refined 161 3 17 368640 552747 114552,
  .refined 162 3 17 368640 552748 114615,
  .refined 163 3 17 368640 552749 114720,
  .refined 164 3 17 368640 552750 114883,
  .refined 165 3 17 368640 552751 115101,
  .refined 166 3 17 368640 552752 115385,
  .refined 167 3 17 368640 552753 115687,
  .refined 168 3 17 368640 552754 115954,
  .refined 169 3 17 368640 552755 116162,
  .refined 170 3 17 368640 552756 116262,
  .refined 171 3 17 368640 552757 116242,
  .refined 172 3 17 368640 552758 116092,
  .refined 173 3 17 368640 552759 115842,
  .refined 174 3 17 368640 552760 115473,
  .refined 175 3 17 368640 552761 115010,
  .refined 176 3 17 368640 552762 114546,
  .refined 177 3 17 368640 552763 114113,
  .refined 178 3 17 368640 552764 113725,
  .refined 179 3 17 368640 552765 113382,
  .refined 180 3 17 368640 552766 113101,
  .refined 181 3 17 368640 552767 112883,
  .refined 182 3 17 368640 552768 112736,
  .refined 183 3 17 368640 552769 112644,
  .refined 184 3 17 368640 552770 112556,
  .refined 185 3 17 368640 552771 112455,
  .refined 186 3 17 368640 552772 112324,
  .refined 187 3 17 368640 552773 112160,
  .refined 188 3 17 368640 552774 111970,
  .refined 189 3 17 368640 552775 111758,
  .refined 190 3 17 368640 552776 111510,
  .refined 191 3 17 368640 552777 111239,
  .refined 192 3 17 368640 552778 110995,
  .refined 193 3 17 368640 552779 110771,
  .refined 194 3 17 368640 552780 110566,
  .refined 195 3 17 368640 552781 110372,
  .refined 196 3 17 368640 552782 110198,
  .refined 197 3 17 368640 552783 110046,
  .refined 198 3 17 368640 552784 109925,
  .refined 199 3 17 368640 552785 109829,
  .refined 200 3 17 368640 552786 109752,
  .refined 201 3 17 368640 552787 109699,
  .refined 202 3 17 368640 552788 109663,
  .refined 203 3 17 368640 552789 109640,
  .refined 204 3 17 368640 552790 109631,
  .refined 205 3 17 368640 552791 109632,
  .refined 206 3 17 368640 552792 109639,
  .refined 207 3 17 368640 552793 109651,
  .refined 208 3 17 368640 552794 109665,
  .refined 209 3 17 368640 552795 109682,
  .refined 210 3 17 368640 552796 109706,
  .refined 211 3 17 368640 552797 109741,
  .refined 212 3 17 368640 552798 109793,
  .refined 213 3 17 368640 552799 109865,
  .refined 214 3 17 368640 552800 109976,
  .refined 215 3 17 368640 552801 110130,
  .refined 216 3 17 368640 552802 110315,
  .refined 217 3 17 368640 552803 110530,
  .refined 218 3 17 368640 552804 110772,
  .refined 219 3 17 368640 552805 111042,
  .refined 220 3 17 368640 552806 111327,
  .refined 221 3 17 368640 552807 111614,
  .refined 222 3 17 368640 552808 111847,
  .refined 223 3 17 368640 552809 112007,
  .refined 224 3 17 368640 552810 112128,
  .refined 225 3 17 368640 552811 112239,
  .refined 226 3 17 368640 552812 112344,
  .refined 227 3 17 368640 552813 112444,
  .refined 228 3 17 368640 552814 112569,
  .refined 229 3 17 368640 552815 112749,
  .refined 230 3 17 368640 552816 113013,
  .refined 231 3 17 368640 552817 113331,
  .refined 232 3 17 368640 552818 113700,
  .refined 233 3 17 368640 552819 114141,
  .refined 234 3 17 368640 552820 114640,
  .refined 235 3 17 368640 552821 115157,
  .refined 236 3 17 368640 552822 115664,
  .refined 237 3 17 368640 552823 116116,
  .refined 238 3 17 368640 552824 116394,
  .refined 239 3 17 368640 552825 116465,
  .refined 240 3 17 368640 552826 116405,
  .refined 241 3 17 368640 552827 116219,
  .refined 242 3 17 368640 552828 115940,
  .refined 243 3 17 368640 552829 115591,
  .refined 244 3 17 368640 552830 115241,
  .refined 245 3 17 368640 552831 114940,
  .refined 246 3 17 368640 552832 114723,
  .refined 247 3 17 368640 552833 114567,
  .refined 248 3 17 368640 552834 114453,
  .refined 249 3 17 368640 552835 114409,
  .refined 250 3 17 368640 552836 114399,
  .refined 251 3 17 368640 552837 114407,
  .refined 252 3 17 368640 552838 114420,
  .refined 253 3 17 368640 552839 114416,
  .refined 254 3 17 368640 552840 114346,
  .refined 255 3 17 368640 552841 114188,
  .refined 256 3 17 368640 552842 113987,
  .refined 257 3 17 368640 552843 113752,
  .refined 258 3 17 368640 552844 113500,
  .refined 259 3 17 368640 552845 113244,
  .refined 260 3 17 368640 552846 113007,
  .refined 261 3 17 368640 552847 112800,
  .refined 262 3 17 368640 552848 112634,
  .refined 263 3 17 368640 552849 112510,
  .refined 264 3 17 368640 552850 112420,
  .refined 265 3 17 368640 552851 112368,
  .refined 266 3 17 368640 552852 112342,
  .refined 267 3 17 368640 552853 112339,
  .refined 268 3 17 368640 552854 112365,
  .refined 269 3 17 368640 552855 112401,
  .refined 270 3 17 368640 552856 112447,
  .refined 271 3 17 368640 552857 112488,
  .refined 272 3 17 368640 552858 112525,
  .refined 273 3 17 368640 552859 112550,
  .refined 274 3 17 368640 552860 112571,
  .refined 275 3 17 368640 552861 112603,
  .refined 276 3 17 368640 552862 112658,
  .refined 277 3 17 368640 552863 112746,
  .refined 278 3 17 368640 552864 112863,
  .refined 279 3 17 368640 552865 113030,
  .refined 280 3 17 368640 552866 113229,
  .refined 281 3 17 368640 552867 113465,
  .refined 282 3 17 368640 552868 113720,
  .refined 283 3 17 368640 552869 113992,
  .refined 284 3 17 368640 552870 114281,
  .refined 285 3 17 368640 552871 114594,
  .refined 286 3 17 368640 552872 114941,
  .refined 287 3 17 368640 552873 115300,
  .refined 288 3 17 368640 552874 115680,
  .refined 289 3 17 368640 552875 116061,
  .refined 290 3 17 368640 552876 116424,
  .refined 291 3 17 368640 552877 116763,
  .refined 292 3 17 368640 552878 117076,
  .refined 293 3 17 368640 552879 117364,
  .refined 294 3 17 368640 552880 117612,
  .refined 295 3 17 368640 552881 117875,
  .refined 296 3 17 368640 552882 118173,
  .refined 297 3 17 368640 552883 118527]

def flatOuterRows : List Row := [
  .flat 88 262144 54 55 1800,
  .flat 87 262144 53 54 1800,
  .flat 86 262144 52 53 1800,
  .flat 85 262144 51 52 1800,
  .flat 84 262144 50 51 1800,
  .flat 83 262144 49 50 1800,
  .flat 82 262144 48 49 1800,
  .flat 81 262144 47 48 1800,
  .flat 80 262144 46 47 1800,
  .flat 79 262144 45 46 1800,
  .flat 78 262144 44 45 1800,
  .flat 77 262144 43 44 1800,
  .flat 76 262144 42 43 1800,
  .flat 75 262144 41 42 1800,
  .flat 74 262144 40 41 1800,
  .flat 73 262144 39 40 1800,
  .flat 72 262144 38 39 1800,
  .flat 71 262144 37 38 1800,
  .flat 70 262144 36 37 1800,
  .flat 69 262144 35 36 1800,
  .flat 68 262144 34 35 1800,
  .flat 67 262144 33 34 1800,
  .flat 66 262144 32 33 1800]

def flatInnerRows : List Row := [
  .flat 65 262144 31 32 330,
  .flat 64 262144 30 31 330,
  .flat 63 262144 29 30 330,
  .flat 62 262144 28 29 330,
  .flat 61 262144 27 28 330,
  .flat 60 262144 26 27 330,
  .flat 59 262144 25 26 330,
  .flat 58 262144 24 25 330,
  .flat 57 262144 23 24 330,
  .flat 56 262144 22 23 330,
  .flat 55 262144 21 22 330,
  .flat 54 262144 20 21 330,
  .flat 53 262144 19 20 330,
  .flat 52 262144 18 19 330,
  .flat 51 262144 17 18 330,
  .flat 50 262144 16 17 330,
  .flat 49 262144 15 16 330,
  .flat 48 262144 14 15 330,
  .flat 47 262144 13 14 330,
  .flat 46 262144 12 13 330,
  .flat 45 262144 11 12 330,
  .flat 44 262144 10 11 330,
  .flat 43 262144 9 10 330,
  .flat 42 262144 8 9 330,
  .flat 41 262144 7 8 330,
  .flat 40 262144 6 7 330,
  .flat 39 262144 5 6 330,
  .flat 38 262144 4 5 330,
  .flat 37 1048576 15 16 330,
  .flat 36 1048576 14 15 330,
  .flat 35 1048576 13 14 330,
  .flat 34 1048576 12 13 330,
  .flat 33 1048576 11 12 330,
  .flat 32 1048576 10 11 330,
  .flat 31 1048576 9 10 330,
  .flat 30 1048576 8 9 330,
  .flat 29 1048576 7 8 330,
  .flat 28 1048576 6 7 330,
  .flat 27 1048576 5 6 330,
  .flat 26 1048576 4 5 330,
  .flat 25 4194304 15 16 330,
  .flat 24 4194304 14 15 330,
  .flat 23 4194304 13 14 330,
  .flat 22 4194304 12 13 330,
  .flat 21 4194304 11 12 330,
  .flat 20 4194304 10 11 330,
  .flat 19 4194304 9 10 330,
  .flat 18 4194304 8 9 330,
  .flat 17 4194304 7 8 330,
  .flat 16 4194304 6 7 330,
  .flat 15 4194304 5 6 330,
  .flat 14 4194304 4 5 330,
  .flat 13 16777216 15 16 330,
  .flat 12 16777216 14 15 330,
  .flat 11 16777216 13 14 330,
  .flat 10 16777216 12 13 330,
  .flat 9 16777216 11 12 330,
  .flat 8 16777216 10 11 330,
  .flat 7 16777216 9 10 330,
  .flat 6 16777216 8 9 330,
  .flat 5 4194304 1 2 330,
  .flat 4 16777216 3 4 330,
  .flat 3 16777216 2 3 330,
  .flat 2 16777216 1 2 330,
  .flat 1 16777216 0 1 330]
-- END GENERATED ROWS

inductive Band where
  | first | gapOne | middle | gapTwo | third | gapThree | flatOuter | flatInner
  deriving DecidableEq

def Band.rows : Band → List Row
  | .first => firstRows
  | .gapOne => gapOneRows
  | .middle => middleRows
  | .gapTwo => gapTwoRows
  | .third => thirdRows
  | .gapThree => gapThreeRows
  | .flatOuter => flatOuterRows
  | .flatInner => flatInnerRows

/-- Actual hulls. Two of them extend a little beyond the required ranges. -/
def Band.bounds : Band → Pt × Pt
  | .first => (⟨1, 1⟩, ⟨14809, 11520⟩)
  | .gapOne => (⟨14809, 11520⟩, ⟨823, 640⟩)
  | .middle => (⟨118511, 92160⟩, ⟨45989, 30720⟩)
  | .gapTwo => (⟨45989, 30720⟩, ⟨6899, 4608⟩)
  | .third => (⟨6899, 4608⟩, ⟨27631, 18432⟩)
  | .gapThree => (⟨27631, 18432⟩, ⟨138221, 92160⟩)
  | .flatOuter => (⟨393161, 262144⟩, ⟨12287, 8192⟩)
  | .flatInner => (⟨12287, 8192⟩, ⟨3, 2⟩)

def Band.matchesRow (b : Band) : Row → Bool
  | .continuous .. | .dual .. => decide (b = .first ∨ b = .middle ∨ b = .third)
  | .refined _ g _ _ _ _ => decide ((g = 1 ∧ b = .gapOne) ∨
      (g = 2 ∧ b = .gapTwo) ∨ (g = 3 ∧ b = .gapThree))
  | .flat _ _ _ _ e => decide ((e = 330 ∧ b = .flatInner) ∨ (e = 1800 ∧ b = .flatOuter))

section
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem band_chain (b : Band) : chain b.bounds.1 b.bounds.2 b.rows = true := by
  cases b <;> decide +kernel

theorem band_enclosed (b : Band) : enclosed b.bounds.1 b.bounds.2 b.rows = true := by
  cases b <;> decide +kernel

theorem band_matches (b : Band) : b.rows.all b.matchesRow = true := by
  cases b <;> decide +kernel

theorem row_counts :
    [firstRows.length, gapOneRows.length, middleRows.length, gapTwoRows.length,
      thirdRows.length, gapThreeRows.length, flatOuterRows.length, flatInnerRows.length]
      = [90, 20, 362, 13, 74, 264, 23, 65] := by decide +kernel

def earlyRows : List Row := firstRows ++ middleRows ++ thirdRows

theorem early_counts :
    earlyRows.countP (fun r => match r with | .continuous .. => true | _ => false) = 136 ∧
    earlyRows.countP (fun r => match r with | .dual .. => true | _ => false) = 390 := by
  decide +kernel

end

theorem row_conditions {b : Band} {r : Row} (hr : r ∈ b.rows) :
    b.matchesRow r = true ∧ r.metadata ∧ 0 < r.ends.1.den :=
  ⟨List.all_eq_true.mp (band_matches b) r hr, (enclosed_sound (band_enclosed b) hr).1,
    (enclosed_sound (band_enclosed b) hr).2.1⟩

/-- In every band the closed union is exactly the claimed real interval. -/
theorem band_iff (b : Band) (u : ℝ) :
    Covers b.rows u ↔ b.bounds.1.val ≤ u ∧ u ≤ b.bounds.2.val := by
  constructor
  · rintro ⟨r, hr, hl, hu⟩
    obtain ⟨_, _, hlo, _, hhi⟩ := enclosed_sound (band_enclosed b) hr
    exact ⟨hlo.trans hl, hu.trans hhi⟩
  · exact fun h => chain_sound (band_chain b) h.1 h.2

theorem early_iff (u : ℝ) : Covers earlyRows u ↔
    (1 ≤ u ∧ u ≤ 14809/11520) ∨ (118511/92160 ≤ u ∧ u ≤ 45989/30720) ∨
    (6899/4608 ≤ u ∧ u ≤ 27631/18432) := by
  have h : Covers earlyRows u ↔
      Covers Band.first.rows u ∨ Covers Band.middle.rows u ∨ Covers Band.third.rows u := by
    simp only [earlyRows, Covers, Band.rows, List.mem_append, or_assoc]
    aesop
  rw [h, band_iff, band_iff, band_iff]
  simp [Band.bounds, Pt.val]

def Witnessed (u : ℝ) : Prop := ∃ b : Band, Covers b.rows u

/-- Closed intervals on which the proof actually uses the corresponding row.
The delayed law and the outer flat zone have smaller assigned ranges than their hulls. -/
def Band.assigned : Band → Pt × Pt
  | .gapOne => (⟨14809, 11520⟩, ⟨118511, 92160⟩)
  | .flatOuter => (⟨138221, 92160⟩, ⟨12287, 8192⟩)
  | b => b.bounds

def Assigned (u : ℝ) : Prop :=
  ∃ b : Band, b.assigned.1.val ≤ u ∧ u ≤ b.assigned.2.val ∧ Covers b.rows u

theorem assigned_subset (b : Band) {u : ℝ} (hl : b.assigned.1.val ≤ u)
    (hu : u ≤ b.assigned.2.val) : Covers b.rows u := by
  have lo : b.bounds.1.before b.assigned.1 = true := by cases b <;> decide
  have hi : b.assigned.2.before b.bounds.2 = true := by cases b <;> decide
  exact (band_iff b u).2 ⟨(Pt.before_sound lo).trans hl, hu.trans (Pt.before_sound hi)⟩

private def Span (lo hi : Pt) : Prop :=
  ∀ u : ℝ, lo.val ≤ u → u ≤ hi.val → Assigned u

private theorem one (b : Band) : Span b.assigned.1 b.assigned.2 :=
  fun _ hl hu => ⟨b, hl, hu, assigned_subset b hl hu⟩

private theorem join {a b c d : Pt} (l : Span a b) (r : Span c d)
    (overlap : c.before b = true) : Span a d := by
  intro u hl hd
  rcases le_total u b.val with h | h
  · exact l u hl h
  · exact r u ((Pt.before_sound overlap).trans h) hd

/-- Includes both outer ends and every common boundary. -/
theorem assigned_u {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) : Assigned u := by
  have a := join (one .first) (one .gapOne) (by decide)
  have b := join a (one .middle) (by decide)
  have c := join b (one .gapTwo) (by decide)
  have d := join c (one .third) (by decide)
  have e := join d (one .gapThree) (by decide)
  have f := join e (one .flatOuter) (by decide)
  have g := join f (one .flatInner) (by decide)
  exact g u (by simpa [Band.assigned, Band.bounds, Pt.val] using hl)
    (by simpa [Band.assigned, Band.bounds, Pt.val] using hu)

theorem cover_u {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) : Witnessed u := by
  obtain ⟨b, _, _, h⟩ := assigned_u hl hu
  exact ⟨b, h⟩

theorem witnessed_iff (u : ℝ) : Witnessed u ↔ 1 ≤ u ∧ u ≤ 3/2 := by
  refine ⟨?_, fun h => cover_u h.1 h.2⟩
  rintro ⟨b, hb⟩
  obtain ⟨hl, hu⟩ := (band_iff b u).1 hb
  have low : (Pt.mk 1 1).before b.bounds.1 = true := by cases b <;> decide
  have high : b.bounds.2.before ⟨3, 2⟩ = true := by cases b <;> decide
  simpa [Pt.val] using And.intro ((Pt.before_sound low).trans hl)
    (hu.trans (Pt.before_sound high))

/-- The particular subinterval assigned to the delayed-coordinate argument. -/
theorem delay_range {u : ℝ} (hl : 14809/11520 ≤ u) (hu : u ≤ 118511/92160) :
    13821/18432 ≤ (3-u)/(1+u) ∧ (3-u)/(1+u) ≤ 13827/18432 := by
  have hp : 0 < 1 + u := by linarith
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith

theorem endpoint_identities :
    (138221/92160 : ℝ) / (3-138221/92160) = 138221/138259 ∧
    (3/2 : ℝ) - 138221/92160 = 19/92160 ∧
    (3/2 : ℝ) - 12287/8192 = 1/8192 := by norm_num

theorem cover_t {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    Witnessed (3*t/(1+t)) := by
  have hp : 0 < 1 + t := by linarith
  exact cover_u ((le_div_iff₀ hp).2 (by linarith)) ((div_le_iff₀ hp).2 (by linarith))

theorem assigned_t {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    Assigned (3*t/(1+t)) := by
  obtain ⟨h, k⟩ := (witnessed_iff _).1 (cover_t hl hu)
  exact assigned_u h k

theorem inverse_t {t : ℝ} (hl : 1/2 ≤ t) :
    (3*t/(1+t)) / (3-3*t/(1+t)) = t := by
  have hp : 0 < 1 + t := by linarith
  have hq : 0 < 3-3*t/(1+t) := sub_pos.mpr ((div_lt_iff₀ hp).2 (by linarith))
  rw [div_eq_iff hq.ne']
  field_simp
  ring

theorem inverse_u {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) :
    1/2 ≤ u/(3-u) ∧ u/(3-u) ≤ 1 ∧ 3*(u/(3-u))/(1+u/(3-u)) = u := by
  have hp : 0 < 3-u := by linarith
  have hq : 0 < 1+u/(3-u) := by positivity
  refine ⟨(le_div_iff₀ hp).2 (by linarith), (div_le_iff₀ hp).2 (by linarith), ?_⟩
  rw [div_eq_iff hq.ne']
  field_simp
  ring

/-- A real slope is in the basic band exactly when it is the inverse image
of a parameter belonging to one of the listed closed witness intervals. -/
theorem slope_iff (t : ℝ) :
    (1/2 ≤ t ∧ t ≤ 1) ↔ ∃ u : ℝ, Witnessed u ∧ u/(3-u) = t := by
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨_, cover_t hl hu, inverse_t hl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hl, hh⟩ := (witnessed_iff u).1 hu
    exact ⟨(inverse_u hl hh).1, (inverse_u hl hh).2.1⟩

end Favard.Cover
