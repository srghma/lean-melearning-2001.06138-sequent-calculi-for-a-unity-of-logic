
// Linear Logic Symbols
#let tensor = symbol("⊗")
#let oplus  = symbol("⊕")
#let par    = symbol("⅋")

// ==========================================
// PAGE 1: Classical Logic
// ==========================================

= Sequent Calculus for Classical Logic

Let $alpha, beta, gamma$ denote atomic propositions, $A, B, C$ denote formulas constructed using the connectives $and, or, ->, not$, and $Gamma, Delta, Pi, Lambda$ denote (possibly empty) lists of formulas. Sequents can be proved in classical logic using the following rules.

Initial Sequents
$ A tack.r A $

Cut Rule
$ (Gamma tack.r Lambda, A quad A, Delta tack.r Pi) / (Gamma, Delta tack.r Lambda, Pi) quad ("cut") $

Exchange Rules
$ (Gamma, A, B, Delta tack.r Pi) / (Gamma, B, A, Delta tack.r Pi) quad ("L exch")
  wide
  (Gamma tack.r Pi, A, B, Lambda) / (Gamma tack.r Pi, B, A, Lambda) quad ("R exch") $

Contraction Rules
$ (A, A, Gamma tack.r Pi) / (A, Gamma tack.r Pi) quad ("L contr")
  wide
  (Gamma tack.r Pi, A, A) / (Gamma tack.r Pi, A) quad ("R contr") $

Weakening Rules
$ (Gamma tack.r Pi) / (A, Gamma tack.r Pi) quad ("L weak")
  wide
  (Gamma tack.r Pi) / (Gamma tack.r Pi, A) quad ("R weak") $

Disjunction
$ (A, Gamma tack.r Pi quad B, Gamma tack.r Pi) / (A or B, Gamma tack.r Pi) quad (upright("L") or)
  quad
  (Gamma tack.r Lambda, A) / (Gamma tack.r Lambda, A or B) quad (upright("R") or_1)
  quad
  (Gamma tack.r Lambda, B) / (Gamma tack.r Lambda, A or B) quad (upright("R") or_2) $

Conjunction
$ (A, Gamma tack.r Pi) / (A and B, Gamma tack.r Pi) quad (upright("L") and_1)
  quad
  (B, Gamma tack.r Pi) / (A and B, Gamma tack.r Pi) quad (upright("L") and_2)
  quad
  (Gamma tack.r Lambda, A quad Gamma tack.r Lambda, B) / (Gamma tack.r Lambda, A and B) quad (upright("R") and) $

Implication
$ (Gamma tack.r Lambda, A quad B, Delta tack.r Pi) / (A -> B, Gamma, Delta tack.r Lambda, Pi) quad (upright("L") ->)
  wide
  (A, Gamma tack.r Lambda, B) / (Gamma tack.r Lambda, A -> B) quad (upright("R") ->) $

Negation
$ (Gamma tack.r Lambda, A) / (not A, Gamma tack.r Lambda) quad (upright("L") not)
  wide
  (A, Gamma tack.r Lambda) / (Gamma tack.r Lambda, not A) quad (upright("R") not) $

#pagebreak()

// ==========================================
// PAGE 2: Intuitionistic Logic
// ==========================================

= Sequent Calculus for Intuitionistic Logic

Retain the notation from above, but let $delta C$ denote either the proposition $C$ or the empty list. The following rules are used to give an intuitionistic proof of a sequent.

Initial Sequents
$ A tack.r A $

Cut Rule
$ (Gamma tack.r A quad A, Delta tack.r delta C) / (Gamma, Delta tack.r delta C) quad ("cut") $

Exchange Rules
$ (Gamma, A, B, Delta tack.r delta C) / (Gamma, B, A, Delta tack.r delta C) quad ("L exch") $

Contraction Rules
$ (A, A, Gamma tack.r delta C) / (A, Gamma tack.r delta C) quad ("L contr") $

Weakening Rules
$ (Gamma tack.r delta C) / (A, Gamma tack.r delta C) quad ("L weak")
  wide
  (Gamma tack.r) / (Gamma tack.r A) quad ("R weak") $

Disjunction
$ (A, Gamma tack.r delta C quad B, Gamma tack.r delta C) / (A or B, Gamma tack.r delta C) quad (upright("L") or)
  quad
  (Gamma tack.r A) / (Gamma tack.r A or B) quad (upright("R") or_1)
  quad
  (Gamma tack.r B) / (Gamma tack.r A or B) quad (upright("R") or_2) $

Conjunction
$ (A, Gamma tack.r delta C) / (A and B, Gamma tack.r delta C) quad (upright("L") and_1)
  quad
  (B, Gamma tack.r delta C) / (A and B, Gamma tack.r delta C) quad (upright("L") and_2)
  quad
  (Gamma tack.r A quad Gamma tack.r B) / (Gamma tack.r A and B) quad (upright("R") and) $

Implication
$ (Gamma tack.r A quad B, Delta tack.r delta C) / (A -> B, Gamma, Delta tack.r delta C) quad (upright("L") ->)
  wide
  (A, Gamma tack.r B) / (Gamma tack.r A -> B) quad (upright("R") ->) $

Negation
$ (Gamma tack.r A) / (not A, Gamma tack.r) quad (upright("L") not)
  wide
  (A, Gamma tack.r) / (Gamma tack.r not A) quad (upright("R") not) $


