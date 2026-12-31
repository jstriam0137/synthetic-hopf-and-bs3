{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeComparisonProduct where

-- At these dimensions the cohomology of each product splits into
-- its two coordinate groups. Pullback on the first factor preserves
-- surjectivity and all the kernel tests needed below.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isSurjective)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.Data.Sigma
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙; left-inclusion; right-inclusion)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import AdamsTerms using (H)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import StablePrimitiveClass
open IsGroupHom

_∧c_ : {n : ℕ} {A B : Type} → isConnected n A → isConnected n B →
  isConnected n (Cubical.Data.Sigma._×_ A B)
_∧c_ {n} a b = connected-sigma n a (λ _ → b)

below : (A : Pointed₀) (d : ℕ) → isConnected (2 + d) (typ A) →
  (x : fst (H A d)) → x ≡ 0ₕ∙ d
below A d c = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
  cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) (funExt λ x →
    cong (Tr.rec (hLevelEM ℤ/2 d) (fst f)) (isContr→isProp c Tr.∣ x ∣ Tr.∣ pt A ∣) ∙ snd f))

module Split (d : ℕ) (bound : 2 + d ≤ 82) {A B : Pointed₀}
  (a : isConnected 42 (typ A)) (b : isConnected 42 (typ B)) where
  private module S = StablePrimitiveClass.Split ℤ/2 d 40 40 {A} {B} a b bound using (combine)
  D = Product∙ A B
  l = left-inclusion A B
  r = right-inclusion A B
  p : D →∙ A
  p = fst , refl
  q : D →∙ B
  q = snd , refl

  abstract
    combine : (x : fst (H D d)) → x ≡
      coHomFun∙ d p (coHomFun∙ d l x) +ₕ∙ coHomFun∙ d q (coHomFun∙ d r x)
    combine x = S.combine x _ _ refl refl

module Along (d : ℕ) (bound : 2 + d ≤ 82) {A B C : Pointed₀}
  (a : isConnected 42 (typ A)) (b : isConnected 42 (typ B))
  (c : isConnected 42 (typ C)) (u : A →∙ B) where
  private
    module S = Split d bound {A} {C} a c using (D; combine; l; p; q; r)
    module R = Split d bound {B} {C} b c using (D; combine; l; p; q; r)
    module F = Exact.Functor ℤ/2 d using (compose; homotopy)
    module G = AbGroupStr (snd (H R.D d))

  map : S.D →∙ R.D
  map = (λ y → fst u (fst y) , snd y) , λ i → (cong (fst u) (refl {x = pt A}) ∙ snd u) i , pt C

  abstract
    onto : isSurjective (coHomHom∙ {G = ℤ/2} d u) → isSurjective (coHomHom∙ {G = ℤ/2} d map)
    onto h x = T.map (λ { (v , e) →
      (coHomFun∙ d R.p v +ₕ∙ coHomFun∙ d R.q (coHomFun∙ d S.r x)) ,
      pres· (snd (coHomHom∙ d map)) (coHomFun∙ d R.p v) (coHomFun∙ d R.q (coHomFun∙ d S.r x))
      ∙ cong₂ _+ₕ∙_ (F.compose map R.p v ∙ F.homotopy _ (u ∘∙ S.p) (λ t → refl) v
        ∙ sym (F.compose S.p u v) ∙ cong (coHomFun∙ d S.p) e)
        (F.compose map R.q (coHomFun∙ d S.r x) ∙ F.homotopy _ S.q (λ t → refl) (coHomFun∙ d S.r x))
      ∙ sym (S.combine x) }) (h (coHomFun∙ d S.l x))

    ker : (x : fst (H R.D d)) → coHomFun∙ d map x ≡ 0ₕ∙ d →
      coHomFun∙ d u (coHomFun∙ d R.l x) ≡ 0ₕ∙ d
    ker x t = F.compose u R.l x ∙ F.homotopy _ (map ∘∙ S.l) (λ z → refl) x
      ∙ sym (F.compose S.l map x) ∙ cong (coHomFun∙ d S.l) t ∙ pres1 (snd (coHomHom∙ d S.l))

    first : (x : fst (H R.D d)) → coHomFun∙ d map x ≡ 0ₕ∙ d →
      x ≡ coHomFun∙ d R.p (coHomFun∙ d R.l x)
    first x t = R.combine x ∙ cong (coHomFun∙ d R.p (coHomFun∙ d R.l x) +ₕ∙_)
      (cong (coHomFun∙ d R.q) (F.homotopy R.r (map ∘∙ S.r) (λ z i → snd u (~ i) , z) x
        ∙ sym (F.compose S.r map x) ∙ cong (coHomFun∙ d S.r) t ∙ pres1 (snd (coHomHom∙ d S.r)))
        ∙ pres1 (snd (coHomHom∙ d R.q))) ∙ G.+IdR _

    mono : isInjective (coHomHom∙ {G = ℤ/2} d u) → isInjective (coHomHom∙ {G = ℤ/2} d map)
    mono h x t = first x t ∙ cong (coHomFun∙ d R.p) (h _ (ker x t))
      ∙ pres1 (snd (coHomHom∙ d R.p))
