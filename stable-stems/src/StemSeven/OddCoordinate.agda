{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.OddCoordinate where

-- A marked residue map normalized on the actual candidate. It is
-- defined before the binary computation. Its kernel is exactly A[128].
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq; retEq)
open import Cubical.Data.Nat using (ℕ; snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.BoundExhaustion using (finite-equivalence)
open import StemThree.BoundTransfers using (fin-bound; group-equiv-bound)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemThree.CyclicPower as CP
open import StemSeven.FifteenIndex using (module Order15)
open import StemSeven.StableSplit using (Period)
import StemSeven.Divisibility as D
import StemSeven.TorsionTransfer as TT

module On (A : Group₀) (mult : (n : ℕ) → IsGroupHom (snd A) (pos n ℤ[ A ]·_) (snd A))
  (ex : Period A 1920) (v : fst A) (det : D.On.Detects A v 240) where
  scale : ℕ → GroupHom A A
  scale n = (pos n ℤ[ A ]·_) , mult n
  s = scale 15
  B = kerGroup s
  module H = GroupStr (snd A)
  open IsGroupHom
  private
    act : ℕ → fst A → fst A
    act n x = pos n ℤ[ A ]· x
    b = act 256 v

  abstract
    lands : (x : fst A) → act 15 (act 256 x) ≡ H.1g
    lands x = sym (multiply A x 15 256) ∙ multiply A x 2 1920
      ∙ cong (act 2) (ex x) ∙ rUnitℤ· A (pos 2)
    fixes : (x : fst A) → act 15 x ≡ H.1g → act 256 x ≡ x
    fixes x p = multiply A x 2 128 ∙ snd (TT.inverse 15 128 2 17 refl) A x p
    at-three : ¬ act 5 b ≡ H.1g
    at-three p = snotz {n = 79} (det 1280 (multiply A v 5 256 ∙ p))
    at-five : ¬ act 3 b ≡ H.1g
    at-five p = snotz {n = 47} (det 768 (multiply A v 3 256 ∙ p))

  private
    module P = CP.Generated A b 14 (lands v)
    module R = Order15 A b (lands v) at-three at-five
    f : Fin 15 → fst B
    f i = P.map i , R.annihilates i
    project : GroupHom A B
    fst project x = act 256 x , lands x
    snd project = makeIsGroupHom λ x y → kerGroup≡ s (pres· (mult 256) x y)

  module With (e : GroupEquiv (ℤGroup/ 15) B) where
    chart : GroupEquiv (ℤGroup/ 15) B
    chart = (f , finite-equivalence {m = 15} (GroupStr.is-set (snd B))
      (group-equiv-bound e (fin-bound 15)) f (λ p → R.mono (cong fst p))) ,
      makeIsGroupHom λ i j → kerGroup≡ s (pres· (snd P.hom) i j)

    χ : GroupHom A (ℤGroup/ 15)
    χ = compGroupHom project (GroupEquiv→GroupHom (invGroupEquiv chart))

    abstract
      one : fst χ v ≡ (1 , tt)
      one = cong (fst (fst (invGroupEquiv chart))) (kerGroup≡ s (sym (H.·IdR b)))
        ∙ retEq (fst chart) (1 , tt)
      read : (x : fst A) → fst (f (fst χ x)) ≡ act 256 x
      read x = cong fst (secEq (fst chart) (fst project x))
      kernel : (x : fst A) → isInKer χ x → act 128 x ≡ H.1g
      kernel x p = sym (H.·IdR _) ∙ cong (act 128 x H.·_)
        (sym (rUnitℤ· A (pos 7)) ∙ cong (act 7) (sym (sym (read x) ∙ cong P.map p))
          ∙ sym (multiply A x 7 256)) ∙ join x ∙ ex x
        where
        join : (z : fst A) → act 128 z H.· act 1792 z ≡ act 1920 z
        join z = sym (Cubical.Algebra.Group.ZAction.distrℤ· A z (pos 128) (pos 1792))
      killed : (x : fst A) → act 128 x ≡ H.1g → isInKer χ x
      killed x p = cong (fst (fst (invGroupEquiv chart)))
        (kerGroup≡ s (multiply A x 2 128 ∙ cong (act 2) p ∙ rUnitℤ· A (pos 2)))
        ∙ pres1 (snd (invGroupEquiv chart))
