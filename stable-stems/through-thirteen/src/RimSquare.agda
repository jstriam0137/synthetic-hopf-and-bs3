{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimSquare where

-- The two-cell James stage gives a geometric null of yη₇
-- with known projection to the top cell.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; Susp; Susp∙; suspFun; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Relation.Nullary using (¬_)
open import SuspendedClasses using (pointed)
open import LowProducts using (η; ν)
open import Cubical.HITs.Join using (join; inl; inr; push)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join; IsoSphereJoin)
open import Cubical.Homotopy.Whitehead using ([_∣_]-pre)
open import Cubical.HITs.Sn using (σS)
import Cubical.HITs.Pushout as P
import StemSeven.JamesReading as J₂
open import StemSeven.JamesEta using (module W₄)

private
  module M = J₂.J₂
  pre = [_∣_]-pre {n = 3} {m = 3} (idfun∙ (S₊∙ 4)) (idfun∙ (S₊∙ 4))
  fold-to-pre : (x : join (S₊ 3) (S₊ 3))
    → fold⋁ (M.W x) ≡ fst pre x
  fold-to-pre (inl x) = refl
  fold-to-pre (inr x) = refl
  fold-to-pre (push a b i) j = helper j i
    where
    helper : cong (fold⋁ ∘ M.W) (push a b) ≡ (σS b ∙ refl) ∙ σS a ∙ refl
    helper = cong-∙∙ fold⋁ _ _ _ ∙ doubleCompPath≡compPath _ _ _
      ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

  j = sphere→Join 3 3

cap : (x : S₊ 7) → Path (typ J₂.stage) (P.inr (fst W₄.w x)) (P.inr north)
cap x = cong P.inr (sym (fold-to-pre (j x))) ∙ sym (P.push (j x)) ∙ P.push (j north)

abstract
  cap-projection : (x : S₊ 7) → cong (fst J₂.collapse) (cap x) ≡
    merid x ∙ sym (merid north)
  cap-projection x = cong-∙ (fst J₂.collapse) (cong P.inr (sym (fold-to-pre (j x))))
      (sym (P.push (j x)) ∙ P.push (j north)) ∙ sym (lUnit _)
    ∙ cong-∙ (fst J₂.collapse) (sym (P.push (j x))) (P.push (j north))
    ∙ cong (λ z → merid z ∙ sym (merid north)) (Iso.sec (IsoSphereJoin 3 3) x)
