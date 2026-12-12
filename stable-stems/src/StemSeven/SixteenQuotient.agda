{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SixteenQuotient where

-- Quotient the seventh stem by the sixfold suspension from π₁₀(S³).
-- Any period in the quotient gives a period upstairs when multiplied
-- by fifteen. This preserves divisibility by sixteen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Functions.Embedding using (_↪_; injEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-assoc; ·-comm; ·-identityˡ; snotz; isSetℕ)
open import Cubical.Data.Nat.Mod using (_mod_; <→mod≡id; mod-idempotent; mod·mod≡mod; zero-charac-gen)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Projection using (G; Projection; SphereFibre)
open import StemSeven.Reduction using (module GG)
open import StemSeven.FromThree using (S; Fifteen)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.Residues using (reduce)
open import StemSeven.SixKernel public using (E)
import StemSeven.SixKernel as K
import StemSeven.JamesResidual as R
import StemSeven.Divisibility as Div
import StemSeven.Cyclic240 as Cyclic

module C = R.Cokernel E (π'-comm 14 {A = S₊∙ 9})

Exponent : Type₀
Exponent = (u : fst S) → pos 15 ℤ[ G ]· fst E u ≡ GG.1g

private
  module Q = GroupStr (snd C.Q)
  module H = GroupStr (snd S)
  open IsGroupHom

  -- Fifteen is its own inverse modulo sixteen.
  cancel : (n : ℕ) → (15 · n) mod 16 ≡ 0 → n mod 16 ≡ 0
  cancel n p = sym (mod-idempotent {n = 16} n)
    ∙ cong (_mod 16) (sym (·-identityˡ (n mod 16)))
    ∙ sym (mod·mod≡mod 16 225 n)
    ∙ cong (_mod 16) (sym (·-assoc 15 15 n))
    ∙ mod·mod≡mod 16 15 (15 · n) ∙ cong (λ t → (15 · t) mod 16) p

  period-index : (i : Fin 15) → pos 15 ℤ[ ℤGroup/ 15 ]· i ≡ (0 , tt)
  period-index i = toℕ-injective {k = 15} (reduce 14 i 15
    ∙ cong (_mod 15) (·-comm 15 (fst i)) ∙ zero-charac-gen 15 (fst i))

abstract
  period : Fifteen → (u : fst S) → pos 15 ℤ[ S ]· u ≡ H.1g
  period f u = cong (pos 15 ℤ[ S ]·_) (sym (secEq (fst f) u))
    ∙ sym (homPresℤ· (GroupEquiv→GroupHom f) (invEq (fst f) u) (pos 15))
    ∙ cong (fst (fst f)) (period-index (invEq (fst f) u)) ∙ pres1 (snd f)

  exponent : Fifteen → Exponent
  exponent f u = sym (homPresℤ· E u (pos 15))
    ∙ cong (fst E) (period f u) ∙ pres1 (snd E)

  injective : (q : Map) → Chart q → isContr (π' 11 (S₊∙ 7))
    → (h : Projection) → SphereFibre h → Fifteen → isInjective E
  injective q chart e h fibre f u p = sym (cong (u H.·_) (period f u) ∙ H.·IdR u)
    ∙ multiply S u 2 8 ∙ cong (pos 2 ℤ[ S ]·_) (K.On.kernel q chart e h fibre u p)
    ∙ rUnitℤ· S (pos 2)

module On (x : fst G) (detect : Div.On.Detects G x 16) (killed : Exponent) where
  y = fst C.project x
  module D = Div.On C.Q y
  module Powers = Cyclic.Distinct C.Q y 15
  open Powers public using (powers)

  abstract
    divides : D.Detects 16
    divides n p = PT.rec (isSetℕ _ _) (λ { (u , eq) → cancel n
      (detect (15 · n) (multiply G x 15 n ∙ cong (pos 15 ℤ[ G ]·_) (sym eq) ∙ killed u)) })
      (C.kernel _ (homPresℤ· C.project x (pos n) ∙ p))

    apart : D.Apart 15
    apart (i , u) p = snotz
      (sym (<→mod≡id (suc i) 16 (<ᵗ→< {n = suc i} {m = 16} u)) ∙ divides (suc i) p)

    distinct : {i j : Fin 16} → powers i ≡ powers j → i ≡ j
    distinct {i} {j} p = toℕ-injective {k = 16} (D.distinct 15 apart i j p)

  embedding : Fin 16 ↪ fst C.Q
  embedding = powers , injEmbedding Q.is-set distinct

  equivalence : Bound 16 (fst C.Q) → GroupEquiv (ℤGroup/ 16) C.Q
  equivalence b = Powers.From.equivalence b distinct

  at-one : (b : Bound 16 (fst C.Q)) → fst (fst (equivalence b)) (1 , tt) ≡ fst C.project x
  at-one b = Q.·IdR y
