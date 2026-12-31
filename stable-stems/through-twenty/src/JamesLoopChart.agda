{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module JamesLoopChart where

-- For bracket calculations, move the James invariant to the loop
-- space of the second stage. There it is literal postcomposition
-- with the boundary, followed by the inverse of the rim inclusion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
import StemSeven.JamesStage as Stage
import AdditiveAdjunction
import JamesInvariant
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣ)
import Cubical.HITs.SetTruncation as ST
import EtaAdjointBoundary
import StemSeven.EtaPre as Pre

module At (r k : ℕ)
  (let n = suc k)
  (read-size : suc (suc n) + 2 ≤ 3 · Stage.At.d r)
  (rim-size : suc n + 2 ≤ Stage.At.t r) where
  module J = JamesInvariant.James r k read-size rim-size
  module M = Stage.At r
  X = Ω M.stage
  b = boundary M.bottom
  adj = GroupIso→GroupEquiv (AdditiveAdjunction.On.At.adj M.stage n)
  under : GroupEquiv J.Y (π'Gr n X)
  under = compGroupEquiv (invGroupEquiv J.read-equiv) adj
  post = π'∘∙Hom n b
  restore = invGroupEquiv under

  abstract
    value : (x : fst J.Y) → fst post (fst (fst under) x) ≡ fst J.post (fst J.H x)
    value x = sym (J.value (invEq (fst J.read-equiv) x)) ∙
      cong (λ z → fst J.post (fst J.H z)) (secEq (fst J.read-equiv) x)

    read : (x : fst (π'Gr n X)) →
      fst J.H (fst (fst restore) x) ≡ invEq (fst J.rim-equiv) (fst post x)
    read x = sym (retEq (fst J.rim-equiv) (fst J.H (fst (fst restore) x)))
      ∙ cong (invEq (fst J.rim-equiv)) (sym (value (fst (fst restore) x)) ∙ cong (fst post) (secEq (fst under) x))

module Right (r k : ℕ)
  (let n = suc k)
  (a : suc (suc n) + 2 ≤ 3 · Stage.At.d r)
  (b : suc n + 2 ≤ Stage.At.t r)
  {m : ℕ} (β : S₊∙ (suc m) →∙ S₊∙ (suc k))
  (c : suc (suc (suc m)) + 2 ≤ 3 · Stage.At.d r)
  (d : suc (suc m) + 2 ≤ Stage.At.t r) where
  private module A = At r k a b
  module B = At r m c d
  module M = Stage.At r
  u = suspMap m β
  v = suspMap (suc m) u
  w = suspMap (suc (suc m)) v

  private
    abstract
      realizes : (x : fst A.J.V) →
        fst B.J.R.realize (ST.map (_∘∙ v) x) ≡ ST.map (_∘∙ w) (fst A.J.R.realize x)
      realizes = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
        (ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl })
          , rUnit refl)
        ∙ cong (botᵣ {A = M.X} (suc (suc n)) (M.read ∘∙ f) ∘∙_) (Pre.With.to-normal v))

      read : (x : fst A.J.Y) →
        invEq (fst B.J.read-equiv) (ST.map (_∘∙ w) x) ≡ ST.map (_∘∙ v) (invEq (fst A.J.read-equiv) x)
      read x = cong (invEq (fst B.J.read-equiv)) (cong (ST.map (_∘∙ w)) (sym (secEq (fst A.J.read-equiv) x))
        ∙ sym (realizes (invEq (fst A.J.read-equiv) x))) ∙ retEq (fst B.J.read-equiv) _

  abstract
    natural : (x : fst A.J.Y) →
      fst (fst B.under) (ST.map (_∘∙ w) x) ≡ ST.map (_∘∙ u) (fst (fst A.under) x)
    natural x = cong (fst (fst B.adj)) (read x)
      ∙ EtaAdjointBoundary.With.down u M.stage (invEq (fst A.J.read-equiv) x)
