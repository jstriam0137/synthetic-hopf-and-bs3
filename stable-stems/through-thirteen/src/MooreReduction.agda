{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreReduction where

-- Untruncated change of Moore degree. The square is part of the data,
-- since merely knowing its degree does not determine the map of cones.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_; _·_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.Homotopy.Group.Base using (1Π; ∙Π; ∙Π-assoc; ∙Π-lUnit; ∙Π∘∙)
open import BoundaryLift using (pinchMultiple)
open import HopfInvariantOne.Geometry.CofiberCounit using (cofiber-map∙; connecting-natural∙)
open import LowMooreChange using (Change)
import LowMoore

module Fold {n : ℕ} {Y : Pointed₀} (u : S₊∙ (suc n) →∙ Y) where
  private
    times : ℕ → S₊∙ (suc n) →∙ Y
    times = λ k → pinchMultiple k u

  opaque
    plus : (k l : ℕ) → times (k + l) ≡ ∙Π (times k) (times l)
    plus zero l = sym (∙Π-lUnit (times l))
    plus (suc k) l = cong (∙Π u) (plus k l) ∙ ∙Π-assoc u (times k) (times l)

    natural : (k : ℕ) → times k ≡ u ∘∙ LowMoore.Space.degree n k
    natural zero = sym (constantPointed≡ _ (funExt λ _ → snd u))
    natural (suc k) = cong₂ ∙Π (sym (∘∙-idˡ u)) (natural k)
      ∙ sym (∙Π∘∙ n (idfun∙ _) (LowMoore.Space.degree n k) u)

    multiply : (k l : ℕ) → times (k · l) ≡ pinchMultiple k (times l)
    multiply zero l = refl
    multiply (suc k) l = plus l (k · l) ∙ cong (∙Π (times l)) (multiply k l)

module Degree (n k l : ℕ) where
  module A = LowMoore.Space n (k · l)
  module B = LowMoore.Space n l
  module D = LowMoore.Space n k

  opaque
    square : A.degree ≡ B.degree ∘∙ D.degree
    square = Fold.multiply (idfun∙ A.S) k l ∙ Fold.natural B.degree k

private
  open Degree 4 2 4
  commutes : (x : S₊ 5) → fst A.degree x ≡ fst B.degree (fst D.degree x)
  commutes x i = fst (square i) x

reduction : Change
Change.reduce reduction = cofiber-map∙ (fst A.degree) (fst B.degree) (fst D.degree) (idfun _) commutes
Change.bottom reduction = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , sym (rUnit refl))
Change.top reduction = connecting-natural∙ (fst A.degree) (fst B.degree) (fst D.degree) (idfun _) commutes
