{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TwoPart where

-- Even if the degree-one James boundary is unresolved, the ambiguity
-- is killed by three. The CRT idempotent 225 is 1 modulo 16 and 0
-- modulo 45. It projects onto the 16-torsion under the image exponent.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_; suc; snotz; ·-identityˡ)
open import Cubical.Data.Nat.Mod using (_mod_; <→mod≡id; mod-idempotent; mod·mod≡mod)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Projection using (G)
open import StemSeven.Reduction using (module GG)
open import StemSeven.SixBound using (module C)
open import StemSeven.SixOdd using (module High)
open import StemSeven.TripleEight using (triple)
open import StemSeven.SixteenQuotient using (Exponent)
open import StemSeven.BoundaryCriterion using (Multiple)
import StemSeven.TorsionTransfer as TT
import StemSeven.Divisibility as Div
import StemSeven.Cyclic240 as Cy

Tripled = ImageBound 16 (λ g → pos 3 ℤ[ C.Q ]· fst C.project g)
H = High.group 16
module U = GroupStr (snd H)
incl : GroupHom H G
incl = fst , makeIsGroupHom (λ _ _ → refl)

private
  test : GroupHom H C.Q
  test = compGroupHom incl (compGroupHom (triple G (π'-comm 14)) C.project)
  inv = TT.inverse 16 45 5 14 refl

module On (small : Tripled) (down : Multiple 48) (exp : Exponent) where
  private
    mono : isInjective test
    mono (x , period) p = kerGroup≡ (High.scale 16)
      (sym (snd inv G x period)
        ∙ cong (pos 5 ℤ[ G ]·_) (multiply G x 15 3 ∙ T.rec (GG.is-set _ _)
          (λ { (a , r) → cong (pos 15 ℤ[ G ]·_) (sym r) ∙ exp a }) (C.kernel _ p))
        ∙ rUnitℤ· G (pos 5))

  abstract
    bound : Bound 16 (fst H)
    bound n f = T.map (λ { (label , eq) → label , λ i j p → isInjective→isMono test mono
      (homPresℤ· C.project (fst (f i)) (pos 3) ∙ eq i j p
        ∙ sym (homPresℤ· C.project (fst (f j)) (pos 3))) })
      (small n (λ i → fst (f i)))

    period : (x : fst G) → pos 720 ℤ[ G ]· x ≡ GG.1g
    period x = multiply G x 15 48 ∙ T.rec (GG.is-set _ _)
      (λ { (a , r) → cong (pos 15 ℤ[ G ]·_) (sym r) ∙ exp a }) (down x)

    in-part : (x : fst G) → pos 16 ℤ[ G ]· (pos 225 ℤ[ G ]· x) ≡ GG.1g
    in-part x = sym (multiply G x 16 225) ∙ multiply G x 5 720
      ∙ cong (pos 5 ℤ[ G ]·_) (period x) ∙ rUnitℤ· G (pos 5)

  module From (x : fst G) (detect : Div.On.Detects G x 16) where
    y : fst H
    y = pos 225 ℤ[ G ]· x , in-part x
    private
      module D = Div.On H y
      module F = Cy.Distinct H y 15

      divides : D.Detects 16
      divides n p = sym (mod-idempotent {n = 16} n)
        ∙ cong (_mod 16) (sym (·-identityˡ (n mod 16)))
        ∙ sym (mod·mod≡mod 16 225 n)
        ∙ detect (225 · n) (cong (λ k → pos k ℤ[ G ]· x) (Cubical.Data.Nat.·-comm 225 n)
          ∙ multiply G x n 225 ∙ sym (homPresℤ· incl y (pos n)) ∙ cong fst p)

      apart : D.Apart 15
      apart (i , r) eq = snotz (sym (<→mod≡id (suc i) 16 (<ᵗ→< {n = suc i} {m = 16} r))
        ∙ divides (suc i) eq)

      separate : {i j : Fin 16} → F.powers i ≡ F.powers j → i ≡ j
      separate {i} {j} p = toℕ-injective {k = 16} (D.distinct 15 apart i j p)

    equivalence : GroupEquiv (ℤGroup/ 16) H
    equivalence = F.From.equivalence bound separate

    at-one : fst (fst (fst equivalence) (1 , tt)) ≡ pos 225 ℤ[ G ]· x
    at-one = cong fst (U.·IdR y)
