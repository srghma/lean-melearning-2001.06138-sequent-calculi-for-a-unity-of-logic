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
$ #text(fill: blue, $ ("Id") quad A tack.r A $) $

Cut
$ #text(fill: blue, $ ("Cut") quad display((Gamma tack.r #blk($Lambda, thin$)A quad A, Delta tack.r Pi) / (Gamma, Delta tack.r #blk($Lambda, thin$)Pi)) $) $

Exchange
$ #text(fill: blue, $ ("XL") quad display((Gamma, A, B, Delta tack.r Pi) / (Gamma, B, A, Delta tack.r Pi)) $)
  wide
  ("XR") quad (Gamma tack.r Pi, A, B, Lambda) / (Gamma tack.r Pi, B, A, Lambda) $

Linear Negation
$ ((\_)^bot upright("L")) quad (Gamma tack.r Lambda, A) / (A^bot, Gamma tack.r Lambda)
  wide
  ((\_)^bot upright("R")) quad (A, Gamma tack.r Lambda) / (Gamma tack.r Lambda, A^bot) $

Multiplicative Conjunction (Tensor)
$ #text(fill: blue, $ (tensor upright("L")) quad display((Gamma, A, B tack.r Pi) / (Gamma, A tensor B tack.r Pi)) $)
  wide
  #text(fill: blue, $ (tensor upright("R")) quad display((Gamma tack.r A#blk($, Pi$) quad Delta tack.r B#blk($, Lambda$)) / (Gamma, Delta tack.r A tensor B#blk($, Pi, Lambda$))) $) $

Multiplicative Disjunction (Par)
$ (par upright("L")) quad (Gamma, A tack.r Pi quad Delta, B tack.r Lambda) / (Gamma, Delta, A par B tack.r Pi, Lambda)
  wide
  (par upright("R")) quad (Gamma tack.r A, B, Pi) / (Gamma tack.r A par B, Pi) $

Additive Conjunction (With)
$ #text(fill: blue, $ (\& upright("L")_i) quad display((Gamma, A_i tack.r Pi) / (Gamma, A_1 \& A_2 tack.r Pi)) $)
  wide
  #text(fill: blue, $ (\& upright("R")) quad display((Gamma tack.r A#blk($, Pi$) quad Gamma tack.r B#blk($, Pi$)) / (Gamma tack.r A \& B#blk($, Pi$))) $) $

Additive Disjunction (Plus)
$ #text(fill: blue, $ (oplus upright("L")) quad display((Gamma, A tack.r Pi quad Gamma, B tack.r Pi) / (Gamma, A oplus B tack.r Pi)) $)
  wide
  #text(fill: blue, $ (oplus upright("R")_i) quad display((Gamma tack.r A_i#blk($, Pi$)) / (Gamma tack.r A_1 oplus A_2#blk($, Pi$))) $) $

Exponentials: Weakening, Contraction, Dereliction, Promotion / Storage
$ #text(fill: blue, $ (!"W") quad display((Gamma tack.r Pi) / (Gamma, !A tack.r Pi)) $)
  wide
  (?"W") quad (Gamma tack.r Pi) / (Gamma tack.r ?A, Pi) $

$ #text(fill: blue, $ (!"C") quad display((Gamma, !A, !A tack.r Pi) / (Gamma, !A tack.r Pi)) $)
  wide
  (?"C") quad (Gamma tack.r ?A, ?A, Pi) / (Gamma tack.r ?A, Pi) $

$ #text(fill: blue, $ (!"D") quad display((Gamma, A tack.r Pi) / (Gamma, !A tack.r Pi)) $)
  wide
  (?"D") quad (Gamma tack.r A, Pi) / (Gamma tack.r ?A, Pi) $

$ (? upright("L")^(!?)) quad (!Gamma, B tack.r ?Pi) / (!Gamma, ?B tack.r ?Pi)
  wide
  #text(fill: blue, $ (! upright("R")^(!?)) quad display((!Gamma tack.r B#blk($, ?Pi$)) / (!Gamma tack.r !B#blk($, ?Pi$))) $) $