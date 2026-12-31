{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module DetectedQuarter where

-- A detector vanishing on the long generator and seeing the
-- short generator recognizes either sign of the long generator.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C)
open import JointInvolutionReading using (M; a; b)
import StemSeven.Signs as Signs
open IsGroupHom

module At {G Y : Group₀} (h : GroupHom M G) (r : GroupHom G Y)
    (off : isInKer r (fst h a)) (seen : ¬ isInKer r (fst h b)) where
  private
    module A = GroupStr (snd Y)
    module V = GroupStr (snd M)
    module C₄ = Chart 3 (C 4) idGroupEquiv
    p = compGroupHom h r
    j : GroupHom (C 4) M
    j = (λ x → x , fzero) , makeIsGroupHom (λ _ _ → refl)
    q = compGroupHom j p

    abstract
      vanishes : (x : fst (C 4)) → isInKer q x
      vanishes x = cong (fst q) (sym (C₄.generates x))
        ∙ homPresℤ· q C₄.generator (pos (fst x)) ∙ cong (pos (fst x) ℤ[ Y ]·_) off
        ∙ rUnitℤ· Y _

      bit : (x : fst (C 4)) (y : fst (C 2)) → isInKer p (x , y) → y ≡ fzero
      bit x = ℤ/2-elim {A = λ y → isInKer p (x , y) → y ≡ fzero}
        (λ _ → refl) (λ t → Empty.rec (seen (sym (A.·IdL _)
          ∙ cong (A._· fst p b) (sym (vanishes x))
          ∙ sym (pres· (snd p) (x , fzero) b)
          ∙ cong (fst p) (≡-× (GroupStr.·IdR (snd (C 4)) x) refl) ∙ t)))

      sign : (x : fst (C 4)) → ¬ Period 2 M (x , fzero) → Signs.At.Signed M (x , fzero) a
      sign (0 , _) t = Empty.rec (t refl)
      sign (1 , _) t = inl refl
      sign (2 , _) t = Empty.rec (t refl)
      sign (3 , _) t = inr refl
      sign (4 , ()) t

  abstract
    identify : (v : fst M) → isInKer r (fst h v) → ¬ Period 2 G (fst h v) →
      Signs.At.Signed G (fst h v) (fst h a)
    identify (x , y) t s = Signs.At.map G h
      (subst (λ z → Signs.At.Signed M (x , z) a) (sym (bit x y t))
        (sign x (λ u → s (send {n = 2} h (x , y)
          (subst (λ z → Period 2 M (x , z)) (sym (bit x y t)) u)))))

abstract
  fixed : {G : Group₀} (x y : fst G) → Signs.At.Signed G x y → Period 2 G y → x ≡ y
  fixed x y (inl e) t = e
  fixed {G} x y (inr e) t = e ∙ GroupTheory.·CancelL G y
    (GroupStr.·InvR (snd G) y ∙ sym t ∙ Signs.At.double G y)
