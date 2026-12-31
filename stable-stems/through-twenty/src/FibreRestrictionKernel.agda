{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FibreRestrictionKernel where

-- In the stable range, restricting a fibre by a change of base
-- kills exactly the classes coming from the kernel on the base.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import AdamsTerms using (H; module At)
open import Cubical.Homotopy.Connected using (isConnected)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom

open import Cubical.Foundations.Equiv using (retEq)
import StableFiberPullback as Pull
import StableFiberCohomology as ExactSequence
import FibreBoundaryNaturality as Natural

module Along {A B C : Pointed₀} (n d : ℕ) (f : A →∙ B) (u : C →∙ A)
    (a : isConnected (2 + n) (typ A)) (b : isConnected (3 + n) (typ B))
    (c : isConnected (2 + n) (typ C)) (bound : suc d ≤ suc n + suc n) where
  module P = Pull.At n f a b ℤ/2 using (F; p)
  module Q = Pull.At n (f ∘∙ u) c b ℤ/2 using (p)
  module M = Pull.At.Range n f a b ℤ/2 d bound using (j)
  module N = Pull.At.Range n (f ∘∙ u) c b ℤ/2 d bound using (from-target)
  module R = Natural.Map (Natural.Pull.pre f u) using (h; projects; pulls)
  open R public using (h)
  private
    module F = Exact.Functor ℤ/2 d using (compose; constant; homotopy)
    module G = AbGroupStr (snd (H P.F d))
    module D = ExactSequence.At.Range n f a b ℤ/2 d bound using (boundary; δ)
    module V = ExactSequence.At.Range.D n f a b ℤ/2 d bound using (connecting; kernel-connecting-image-restriction)
    module H₀ = ExactSequence.At.Range.High n f a b ℤ/2 d bound using (iso; pull)
    module V′ = ExactSequence.At.Range.D n (f ∘∙ u) c b ℤ/2 d bound using (connecting)
    module H′ = ExactSequence.At.Range.High n (f ∘∙ u) c b ℤ/2 d bound using (iso; down)
    abstract
      boundary : (x : fst (H P.F d)) → coHomFun∙ d h x ≡ 0ₕ∙ d →
        fst V.connecting x ≡ 0ₕ∙ (suc d)
      boundary x k = sym (D.boundary x) ∙ cong H₀.pull zero-δ ∙ pres1 (snd H₀.iso)
        where
        zero-δ : fst D.δ x ≡ 0ₕ∙ (suc d)
        zero-δ = sym (Exact.Functor.identity ℤ/2 (suc d) B (fst D.δ x))
          ∙ sym (retEq (fst H′.iso) _)
          ∙ cong H′.down (R.pulls d x (fst D.δ x) (D.boundary x)
            ∙ cong (fst V′.connecting) k ∙ pres1 (snd V′.connecting)
            ∙ sym (pres1 (snd H′.iso)))
          ∙ retEq (fst H′.iso) _

  Result : fst (H P.F d) → Type
  Result x = Σ[ y ∈ fst (H A d) ] (coHomFun∙ d P.p y ≡ x) × (coHomFun∙ d u y ≡ 0ₕ∙ d)
  module At-map (x : fst (H P.F d)) (k : coHomFun∙ d h x ≡ 0ₕ∙ d) where
    private
      abstract
        restrict : (y : fst (H A d)) → coHomFun∙ d P.p y ≡ x →
          coHomFun∙ d Q.p (coHomFun∙ d u y) ≡ 0ₕ∙ d
        restrict y e = F.compose Q.p u y ∙ F.homotopy _ (P.p ∘∙ h) R.projects y
          ∙ sym (F.compose h P.p y) ∙ cong (coHomFun∙ d h) e ∙ k
        adjust : (y : fst (H A d)) → coHomFun∙ d P.p y ≡ x →
          (z : fst (H B d)) → coHomFun∙ d (f ∘∙ u) z ≡ coHomFun∙ d u y → Result x
        adjust y e z t = y +ₕ∙ coHomFun∙ d f z ,
          (pres· (snd M.j) y (coHomFun∙ d f z) ∙ cong₂ G._+_ e (F.compose P.p f z
            ∙ F.homotopy _ (const∙ P.F B) (λ v → snd v) z ∙ F.constant P.F B z) ∙ G.+IdR _) ,
          (pres· (snd (coHomHom∙ d u)) y (coHomFun∙ d f z)
            ∙ cong (coHomFun∙ d u y +ₕ∙_) (F.compose u f z ∙ t) ∙ At.red-two C d _)
    abstract
      obtain : T.∥ Result x ∥₁
      obtain = T.rec T.squash₁ (λ { (y , e) →
        T.map (λ { (z , t) → adjust y e z t }) (N.from-target _ (restrict y e)) })
        (V.kernel-connecting-image-restriction x (boundary x k))
