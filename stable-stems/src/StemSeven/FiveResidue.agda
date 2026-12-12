{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FiveResidue where

-- A normalized character on the entire group, independent of
-- the missing bounds. Nonzero value always detects 48x ≠ 0.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq; secEq; _≃_; propBiimpl→Equiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)

module On (A : Group₀) (s : GroupHom A A)
  (scale : (x : fst A) → fst s x ≡ pos 5 ℤ[ A ]· x)
  (p : GroupHom A A) (lands : (x : fst A) → pos 5 ℤ[ A ]· fst p x ≡ GroupStr.1g (snd A))
  (fixes : (x : fst A) → pos 5 ℤ[ A ]· x ≡ GroupStr.1g (snd A) → fst p x ≡ x)
  (chart : GroupEquiv (ℤGroup/ 5) (kerGroup s)) where
  private
    module H = GroupStr (snd A)
    module Z = GroupStr (snd (ℤGroup/ 5))
    lift-p : GroupHom A (kerGroup s)
    fst lift-p x = fst p x , scale (fst p x) ∙ lands x
    snd lift-p = makeIsGroupHom (λ x y → kerGroup≡ s (IsGroupHom.pres· (snd p) x y))

  character : GroupHom A (ℤGroup/ 5)
  character = compGroupHom lift-p (GroupEquiv→GroupHom (invGroupEquiv chart))

  abstract
    normalized : (i : fst (ℤGroup/ 5)) → fst character (fst (fst (fst chart) i)) ≡ i
    normalized i = cong (fst (fst (invGroupEquiv chart)))
      (kerGroup≡ s (fixes (fst u) (sym (scale (fst u)) ∙ snd u))) ∙ retEq (fst chart) i
      where
      u : fst (kerGroup s)
      u = fst (fst chart) i

    read : (x : fst A) → fst (fst (fst chart) (fst character x)) ≡ fst p x
    read x = cong fst (secEq (fst chart) (fst lift-p x))

    detects : (x : fst A) → ¬ fst character x ≡ Z.1g → ¬ pos 48 ℤ[ A ]· x ≡ H.1g
    detects x nz e = nz (cong (fst (fst (invGroupEquiv chart)))
      (kerGroup≡ s vanishes) ∙ IsGroupHom.pres1 (snd (invGroupEquiv chart)))
      where
      vanish48 : pos 48 ℤ[ A ]· fst p x ≡ H.1g
      vanish48 = sym (homPresℤ· p x (pos 48)) ∙ cong (fst p) e ∙ IsGroupHom.pres1 (snd p)
      vanishes : fst p x ≡ H.1g
      vanishes = sym (H.·IdR _) ∙ cong (H._·_ (fst p x)) (sym (rUnitℤ· A (pos 19))
        ∙ cong (pos 19 ℤ[ A ]·_) (sym (lands x)) ∙ sym (multiply A (fst p x) 19 5))
        ∙ multiply A (fst p x) 2 48 ∙ cong (pos 2 ℤ[ A ]·_) vanish48 ∙ rUnitℤ· A (pos 2)

    complete : (x : fst A) → pos 240 ℤ[ A ]· x ≡ H.1g →
      ¬ pos 48 ℤ[ A ]· x ≡ H.1g → ¬ fst character x ≡ Z.1g
    complete x period nz e = nz (sym (fixes _ (sym (multiply A x 5 48) ∙ period))
      ∙ homPresℤ· p x (pos 48) ∙ cong (pos 48 ℤ[ A ]·_)
        (sym (read x) ∙ cong (λ i → fst (fst (fst chart) i)) e ∙ cong fst (IsGroupHom.pres1 (snd chart)))
      ∙ rUnitℤ· A (pos 48))
