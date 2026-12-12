{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ThirdChart where

-- A nonzero element killed by three gives a marked chart of any
-- kernel which contains it and has the three-element bound.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as E
open import Cubical.Relation.Nullary.Base using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (finite-equivalence)
import StemThree.CyclicPower as Powers

module On (A : Group₀) (a : fst A)
  (p : pos 3 ℤ[ A ]· a ≡ GroupStr.1g (snd A))
  (nz : ¬ a ≡ GroupStr.1g (snd A)) where
  private
    module H = GroupStr (snd A)
    module C = Powers.Generated A a 2 p

    abstract
      injective : isInjective C.hom
      injective (0 , _) _ = toℕ-injective {k = 3} refl
      injective (1 , _) eq = E.rec (nz (sym (H.·IdR a) ∙ eq))
      injective (2 , _) eq = E.rec (nz (sym (H.·IdR a)
        ∙ cong (a H.·_) (sym eq) ∙ p))
      injective (suc (suc (suc _)) , ())

  module Inside (f : GroupHom A A) (hit : isInKer f a) where
    B = kerGroup f
    private
      family : Fin 3 → fst B
      family i = C.map i , (homPresℤ· f a (pos (fst i))
        ∙ cong (pos (fst i) ℤ[ A ]·_) hit ∙ rUnitℤ· A (pos (fst i)))

      mono : {i j : Fin 3} → family i ≡ family j → i ≡ j
      mono e = isInjective→isMono C.hom injective (cong fst e)

    chart : Bound 3 (fst B) → GroupEquiv (ℤGroup/ 3) B
    chart b = (family , finite-equivalence {m = 3} (GroupStr.is-set (snd B)) b family mono)
      , makeIsGroupHom (λ i j → kerGroup≡ f (IsGroupHom.pres· (snd C.hom) i j))

    at-one : (b : Bound 3 (fst B)) → fst (fst (fst (chart b)) (1 , tt)) ≡ a
    at-one b = H.·IdR a

    marked : (b : Bound 3 (fst B)) → fst (fst (chart b)) (1 , tt) ≡ (a , hit)
    marked b = kerGroup≡ f (at-one b)
