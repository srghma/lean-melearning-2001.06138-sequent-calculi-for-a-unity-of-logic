
// Linear Logic Symbols
#let tensor = symbol("⊗")
#let oplus  = symbol("⊕")
#let par    = symbol("⅋")

// ==========================================
// PAGE 3: Classical Linear Logic
// ==========================================

= Sequent Calculus for Classical Linear Logic

Using the same conventions as above, the following rules are used to prove sequents in classical linear logic.

Initial Sequents
$ A tack.r A $

Cut Rule
$ (Gamma tack.r Lambda, A quad A, Delta tack.r Pi) / (Gamma, Delta tack.r Lambda, Pi) quad ("cut") $

Exchange Rules
$ (Gamma, A, B, Delta tack.r Pi) / (Gamma, B, A, Delta tack.r Pi) quad ("L exch")
  wide
  (Gamma tack.r Pi, A, B, Lambda) / (Gamma tack.r Pi, B, A, Lambda) quad ("R exch") $

Negation
$ (Gamma tack.r Lambda, A) / (A^bot, Gamma tack.r Lambda) quad (upright("L") bot)
  wide
  (A, Gamma tack.r Lambda) / (Gamma tack.r Lambda, A^bot) quad (upright("R") bot) $

Tensor
$ (Gamma, A, B tack.r Pi) / (Gamma, A tensor B tack.r Pi) quad (upright("L") tensor)
  wide
  (Gamma tack.r A, Pi quad Delta tack.r B, Lambda) / (Gamma, Delta tack.r A tensor B, Pi, Lambda) quad (upright("R") tensor) $

Par
$ (Gamma, A tack.r Pi quad Delta, B tack.r Lambda) / (Gamma, Delta, A par B tack.r Pi, Lambda) quad (upright("L") par)
  wide
  (Gamma tack.r A, B, Pi) / (Gamma tack.r A par B, Pi) quad (upright("R") par) $

With
$ (Gamma, A_i tack.r Pi) / (Gamma, A_1 \& A_2 tack.r Pi) quad (upright("L") \&_i)
  wide
  (Gamma tack.r A, Pi quad Gamma tack.r B, Pi) / (Gamma tack.r A \& B, Pi) quad (upright("R") \&) $

Plus
$ (Gamma, A tack.r Pi quad Gamma, B tack.r Pi) / (Gamma, A oplus B tack.r Pi) quad (upright("L") oplus)
  wide
  (Gamma tack.r A_i, Pi) / (Gamma tack.r A_1 oplus A_2, Pi) quad (upright("R") oplus_i) $

Exponential Rules
$ (Gamma tack.r Pi) / (Gamma, !A tack.r Pi) quad (!" weak")
  wide
  (Gamma, !A, !A tack.r Pi) / (Gamma, !A tack.r Pi) quad (!" contr")
  wide
  (Gamma, A tack.r Pi) / (Gamma, !A tack.r Pi) quad (!" der") $

$ (Gamma tack.r Pi) / (Gamma tack.r ?A, Pi) quad (?" weak")
  wide
  (Gamma tack.r ?A, ?A, Pi) / (Gamma tack.r ?A, Pi) quad (?" contr")
  wide
  (Gamma tack.r A, Pi) / (Gamma tack.r ?A, Pi) quad (?" der") $

$ (!Gamma tack.r B, ?Pi) / (!Gamma tack.r !B, ?Pi) quad (! R)
  wide
  (!Gamma, B tack.r ?Pi) / (!Gamma, ?B tack.r ?Pi) quad (? L) $

