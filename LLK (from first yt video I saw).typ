// Linear Logic Symbols
#let tensor = symbol("⊗")
#let oplus  = symbol("⊕")
#let par    = symbol("⅋")

#let blk(body) = text(fill: black, body)

// ==========================================
// PAGE 3: Classical Linear Logic
// ==========================================

= Sequent Calculus for Classical Linear Logic

Using the same conventions as above, the following rules are used to prove sequents in classical linear logic.

Identity
$ #text(fill: blue, $ A tack.r A quad ("Id") $) $

Cut
$ #text(fill: blue, $ display((Gamma tack.r #blk($Lambda, thin$)A quad A, Delta tack.r Pi) / (Gamma, Delta tack.r #blk($Lambda, thin$)Pi)) quad ("Cut") $) $

Exchange
$ #text(fill: blue, $ display((Gamma, A, B, Delta tack.r Pi) / (Gamma, B, A, Delta tack.r Pi)) quad ("XL") $)
  wide
  (Gamma tack.r Pi, A, B, Lambda) / (Gamma tack.r Pi, B, A, Lambda) quad ("XR") $

Linear Negation
$ (Gamma tack.r Lambda, A) / (A^bot, Gamma tack.r Lambda) quad ((\_)^bot upright("L"))
  wide
  (A, Gamma tack.r Lambda) / (Gamma tack.r Lambda, A^bot) quad ((\_)^bot upright("R")) $

Multiplicative Conjunction (Tensor)
$ #text(fill: blue, $ display((Gamma, A, B tack.r Pi) / (Gamma, A tensor B tack.r Pi)) quad (tensor upright("L")) $)
  wide
  #text(fill: blue, $ display((Gamma tack.r A#blk($, Pi$) quad Delta tack.r B#blk($, Lambda$)) / (Gamma, Delta tack.r A tensor B#blk($, Pi, Lambda$))) quad (tensor upright("R")) $) $

Multiplicative Disjunction (Par)
$ (Gamma, A tack.r Pi quad Delta, B tack.r Lambda) / (Gamma, Delta, A par B tack.r Pi, Lambda) quad (par upright("L"))
  wide
  (Gamma tack.r A, B, Pi) / (Gamma tack.r A par B, Pi) quad (par upright("R")) $

Additive Conjunction (With)
$ #text(fill: blue, $ display((Gamma, A_i tack.r Pi) / (Gamma, A_1 \& A_2 tack.r Pi)) quad (\& upright("L")_i) $)
  wide
  #text(fill: blue, $ display((Gamma tack.r A#blk($, Pi$) quad Gamma tack.r B#blk($, Pi$)) / (Gamma tack.r A \& B#blk($, Pi$))) quad (\& upright("R")) $) $

Additive Disjunction (Plus)
$ #text(fill: blue, $ display((Gamma, A tack.r Pi quad Gamma, B tack.r Pi) / (Gamma, A oplus B tack.r Pi)) quad (oplus upright("L")) $)
  wide
  #text(fill: blue, $ display((Gamma tack.r A_i#blk($, Pi$)) / (Gamma tack.r A_1 oplus A_2#blk($, Pi$))) quad (oplus upright("R")_i) $) $

Exponentials: Weakening, Contraction, Dereliction, Promotion / Storage
$ #text(fill: blue, $ display((Gamma tack.r Pi) / (Gamma, !A tack.r Pi)) quad (!"W") $)
  wide
  (Gamma tack.r Pi) / (Gamma tack.r ?A, Pi) quad (?"W") $

$ #text(fill: blue, $ display((Gamma, !A, !A tack.r Pi) / (Gamma, !A tack.r Pi)) quad (!"C") $)
  wide
  (Gamma tack.r ?A, ?A, Pi) / (Gamma tack.r ?A, Pi) quad (?"C") $

$ #text(fill: blue, $ display((Gamma, A tack.r Pi) / (Gamma, !A tack.r Pi)) quad (!"D") $)
  wide
  (Gamma tack.r A, Pi) / (Gamma tack.r ?A, Pi) quad (?"D") $

$ (!Gamma, B tack.r ?Pi) / (!Gamma, ?B tack.r ?Pi) quad (? upright("L")^(!?))
  wide
  #text(fill: blue, $ display((!Gamma tack.r B#blk($, ?Pi$)) / (!Gamma tack.r !B#blk($, ?Pi$))) quad (! upright("R")^(!?)) $) $