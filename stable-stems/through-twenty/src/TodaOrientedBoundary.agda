{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaOrientedBoundary where

-- With the positive loop-to-fibre map, the connecting morphism
-- of the inverse bracket equals the indicated composite.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedFun; isConnected)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
open import SuspendedClasses using (pointed)
import TodaFibreBoundary as B
import LoopInverseAction
import AdditiveAdjunction
open IsGroupHom

module At (n : ℕ) {X Y : Pointed₀} (i : X →∙ Y) where
  module D = B.Data i n
  module Z = GroupStr (snd D.H)
  down = GroupIso→GroupHom (AdditiveAdjunction.On.At.adj Y n)
  post = π'∘∙Hom n (boundary i)
  δ = compGroupHom down post

  Result : Type₁
  Result = {A C : Pointed₀} (f : C →∙ X) (g : A →∙ C) (h : S₊∙ (suc n) →∙ A)
    (x : fst D.H) → D.For.U.Member f g h x → D.For.Witness f g h δ (Z.inv x)

private
  module Strict (n : ℕ) {X : Pointed₀} {D : Type₀} (b : typ X → D)
    (cn : isConnected 3 D) (cf : isConnectedFun 3 b) where
    module A = B.Strict n {X} b cn cf using (module Terminal; H; Y; i; r; δ)
    module R = At n A.i using (module Z; Result; down; post; δ)
    module L = LoopInverseAction.At A.Y n using (action; reverse)
    abstract
      sign : (x : fst A.H) → fst A.δ x ≡ fst R.δ (R.Z.inv x)
      sign x = agrees (fst R.down x) ∙ cong (fst R.post)
        (L.action _ ∙ sym (presinv (snd R.down) x))
        where
        agrees : (a : _) → fst (π'∘∙Hom n A.r) a ≡ fst R.post (fst L.reverse a)
        agrees = S.elim (λ _ → S.isSetPathImplicit) λ u →
          pointed (cf _) _ _ (funExt λ t → cong (pt X ,_) (lUnit (sym (fst u t))))

      theorem : R.Result
      theorem f g h x m = T.map (λ { (v , t , p) → v , t , p ∙ sign x })
        (A.Terminal.lift-value f g h x m)

witness : (n : ℕ) {X Y : Pointed₀} (i : X →∙ Y) → isConnected 3 (typ Y) →
  isConnectedFun 3 (fst i) → At.Result n i
witness n {X} {Y} (b , t) cy cb = J (λ y p → At.Result n {X} {typ Y , y} (b , p))
  (Strict.theorem n {X} b cy cb) t
