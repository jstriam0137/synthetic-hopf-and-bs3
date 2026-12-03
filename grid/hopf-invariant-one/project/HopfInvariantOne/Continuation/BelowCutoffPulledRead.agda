{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BelowCutoffPulledRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; isProp≤)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Algebra.FreeLeadingFormCoefficientChange as Num
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ForwardBarRelativeRepresentative as Rep
import HopfInvariantOne.Geometry.ForwardBarTripleReader as Reader
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.OrdinaryCutoffBarPairing as Pair
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.ForwardBarWordPullback as Pull
import HopfInvariantOne.Geometry.CofiberQuotientNaturality as Cof
import HopfInvariantOne.Geometry.ForwardMilnorReaderSquare as Square
import HopfInvariantOne.Continuation.BelowCutoffRelativeTriple as Triple
import HopfInvariantOne.Comparison.Homology as H

-- The forward reader of the three pulled cofiber rows evaluates on the
-- actual geometric image of the cycle in the target tower.
module At {X Y : Pointed₀} {A B C A′ B′ C′ : EMCoordinates}
  (f : Observations X A) (g : Observations (Stage.next f) B) (j : Observations (Stage.next g) C)
  (f′ : Observations Y A′) (g′ : Observations (Stage.next f′) B′) (j′ : Observations (Stage.next g′) C′)
  (u : X →∙ Y) (v : Stage.next f →∙ Stage.next f′)
  (x : Stage.next g →∙ Stage.next g′) (y : Stage.next j →∙ Stage.next j′)
  (p : u ∘∙ Stage.projection f ≡ Stage.projection f′ ∘∙ v)
  (q : v ∘∙ Stage.projection g ≡ Stage.projection g′ ∘∙ x)
  (e : x ∘∙ Stage.projection j ≡ Stage.projection j′ ∘∙ y)
  (range : G.Cutoffs) (s k w : ℕ) (l₀ : w ≤ 4 + k) (l₁ : w ≤ 3 + k) (l₂ : w ≤ 2 + k)
  (t : ℕ) (ok : t ≤ w) where
  private
    n = k + t
    module F = Full.Layer f (2 + n) using (Coverage; Q)
    module M = Full.Layer g (suc n) using (Coverage; Q)
    module J′ = Full.Layer j n using (Coverage; Q)
    module A₀ = Full.Layer f′ (2 + n) using (Coverage; Q)
    module A₁ = Full.Layer g′ (suc n) using (Coverage; Q)
    module A₂ = Full.Layer j′ n using (Coverage; Q)
    v₀ = Cof.Construction.map (Stage.projection f) (Stage.projection f′) v u p
    v₁ = Cof.Construction.map (Stage.projection g) (Stage.projection g′) x v q
    v₂ = Cof.Construction.map (Stage.projection j) (Stage.projection j′) y x e
    α = Triple.At.map f g j f′ g′ j′ u v x y p q e n
    module S = Square.At range t s α using (module From)
    module Bₜ = Bar.In range t using (B)
    numeric = GroupEquiv→GroupHom (Num.At.numeric (Bₜ.B (suc s)) (Bₜ.B (2 + s)))
  module From (a : F.Coverage) (b : M.Coverage) (c : J′.Coverage)
    (a′ : A₀.Coverage) (b′ : A₁.Coverage) (c′ : A₂.Coverage)
    (w₀ : Ext.At.Values range s (4 + k) w l₀ A₀.Q)
    (w₁ : Ext.At.Values range (suc s) (3 + k) w l₁ A₁.Q)
    (w₂ : Ext.At.Values range (2 + s) (2 + k) w l₂ A₂.Q) where
    private
      pulled₀ = Pull.At.From.values range s (4 + k) w l₀ v₀ w₀
      pulled₁ = Pull.At.From.values range (suc s) (3 + k) w l₁ v₁ w₁
      pulled₂ = Pull.At.From.values range (2 + s) (2 + k) w l₂ v₂ w₂
      module V = Reader.At.From f g j range s k w l₀ l₁ l₂ t ok a b c pulled₀ pulled₁ pulled₂ using (First; Second; module Laws)
      module W = Reader.At.From f′ g′ j′ range s k w l₀ l₁ l₂ t ok a′ b′ c′ w₀ w₁ w₂ using (First; Second; module Laws)
      module E = Rep.At.From f g j range s k w l₀ l₁ l₂ t ok a b c pulled₀ pulled₁ pulled₂ using (module With)
      module E′ = Rep.At.From f′ g′ j′ range s k w l₀ l₁ l₂ t ok a′ b′ c′ w₀ w₁ w₂ using (module With)
      module Middle = Pair.At.From.Covered g g′ x v q range (suc s) (suc k) w l₁ w₁ t ok b b′ using (natural)
    module With (i : V.First) (o : V.Second) (i′ : W.First) (o′ : W.Second) where
      private
        module L = E.With i o using (representative; on-class; on-middle)
        module R = E′.With i′ o′ using (representative; on-class; on-middle)
        module D = S.From (V.Laws.read i o) (W.Laws.read i′ o′) L.representative R.representative L.on-class R.on-class using (natural)
      abstract
        natural : V.Laws.read i o ≡ compGroupHom (H.Induced.onHomologyHom α) (W.Laws.read i′ o′)
        natural = D.natural λ z → L.on-middle z ∙ cong (numeric .fst) (Middle.natural (z .fst))
          ∙ sym (R.on-middle (H.Induced.onCycles α z))

    -- The narrow tower obtains its degree bounds along its own branch.
    -- Only arithmetic inequality proofs vary in this transport.
    module Bounds (i : V.First) (o : V.Second) where
      module WithBounds (h₀ : w ≤ 4 + k) (h₁ : w ≤ 3 + k) (h₂ : w ≤ 2 + k) where
        private module T = Reader.At.From f′ g′ j′ range s k w h₀ h₁ h₂ t ok a′ b′ c′ w₀ w₁ w₂ using (First; Second; module Laws)
        Claim = (i′ : T.First) (o′ : T.Second) →
          V.Laws.read i o ≡ compGroupHom (H.Induced.onHomologyHom α) (T.Laws.read i′ o′)
      abstract
        natural : (h₀ : w ≤ 4 + k) (h₁ : w ≤ 3 + k) (h₂ : w ≤ 2 + k) → WithBounds.Claim h₀ h₁ h₂
        natural h₀ h₁ h₂ = transport (λ a → WithBounds.Claim (isProp≤ l₀ h₀ a) (isProp≤ l₁ h₁ a) (isProp≤ l₂ h₂ a))
          (With.natural i o)
