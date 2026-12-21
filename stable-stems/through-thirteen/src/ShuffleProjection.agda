{-# OPTIONS --safe --cubical --guardedness #-}
module ShuffleProjection where

-- Collapsing the old cell sends the fibre meridian to the
-- corresponding suspension meridian with its original orientation.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp.Base using (Susp; Susp∙; north; south; merid; suspFun∙)
open import Cubical.HITs.Pushout.Base using (inr; push)
open import HopfInvariantOne.Geometry.CofiberCounit using (connecting; connecting∙)
import ShuffleCone

module For {A B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : A →∙ B)
  (p : f ∘∙ g ≡ const∙ _ _) (q : g ∘∙ h ≡ const∙ _ _) where
  module N = ShuffleCone.For f g p
  m : typ A → N.Z
  m x = fst h x , λ i → fst (q i) x
  lift = N.j ∘∙ suspFun∙ m

  private
    path : (x : Susp (typ A)) → connecting (fst g) (fst lift x) ≡ fst (suspFun∙ (fst h)) x
    path north = refl
    path south = refl
    path (merid x i) t = (cong-∙ (connecting (fst g)) (push (fst h x))
      (cong inr (snd (m x))) ∙ sym (rUnit (merid (fst h x)))) t i

  projects : connecting∙ (fst g) ∘∙ lift ≡ suspFun∙ (fst h)
  projects = ΣPathP (funExt path , sym (rUnit _) ∙ cong (cong (connecting (fst g))) (sym (rUnit (snd N.j))))
