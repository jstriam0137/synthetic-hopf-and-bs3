{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteOneSidedRowInjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (retEq; invEq)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Gr
import HopfInvariantOne.Geometry.FiniteIntrinsicAdamsPage as Cover
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as C
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as U
import HopfInvariantOne.Geometry.GeometricBarDualChainSquare as Reverse
import HopfInvariantOne.Geometry.FiniteFullDualSecondPage as Page
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.GeometricTransposeHomotopy as Hom
import HopfInvariantOne.Geometry.OneSidedCompositeFormEvaluation as Compute
import HopfInvariantOne.Geometry.GradedGeometricFormPullback as Pull
import HopfInvariantOne.Geometry.GeometricHomotopyRows as Geom
import HopfInvariantOne.Geometry.ForwardBarTripleReader as Triple
import HopfInvariantOne.Geometry.FiniteBarRowReader as Rows
import HopfInvariantOne.Geometry.ForwardMilnorReaderInjection as Inject
import HopfInvariantOne.Geometry.RelativeComplexPresentation as Relative
import HopfInvariantOne.Comparison.LocalHomotopyComparison as Local

private
  module BitGroup = AbGroupStr (Scalars .snd)
  module F = AbGroupStr (ℤ/2 .snd)
  bit : (x : Scalars .fst) → x BitGroup.+ x ≡ BitGroup.0g
  bit false = refl
  bit true = refl
  two : (x : ℤ/2 .fst) → x F.+ x ≡ F.0g
  two x = sym (retEq (binary .fst) _) ∙ cong (invEq (binary .fst)) (IsGroupHom.pres· (binary .snd) x x
    ∙ bit (binary .fst .fst x) ∙ sym (IsGroupHom.pres1 (binary .snd))) ∙ retEq (binary .fst) _

module Window (base w : ℕ) (room : w ≤ base) (range : Gr.Cutoffs) where
  private
    module T = Stages.Window base w room using (Layer; Tower)
    module B = C.Window base w room range using (module Row; module Pair)
    module G = Geom.Window base w room using (module O; module Layer; module Pair)
    module O = G.O using (Map; module Map; module Row)
    module Cv = Cover.Window base w room using (module Single)
  module At (h : ℕ) {X : Pointed₀} (t : T.Tower (4 + h) X) (s : ℕ) where
    private
      l₀ = t .fst
      l₁ = t .snd .fst
      l₂ = t .snd .snd .fst
      module A = G.Layer l₀ using (row; Z; module A)
      module M = G.Layer l₁ using (row; Z; module A)
      module D = G.Layer l₂ using (row; Z; module A)
      module P₀ = G.Pair {h = 2 + h} {X = X} t using (d)
      module P₁ = G.Pair {h = suc h} (t .snd) using (d)
      module F₀ = B.Row l₀ using (module In; ample)
      module F₁ = B.Row l₁ using (module In; ample)
      module F₂ = B.Row l₂ using (module In; ample)
      module R₀ = U.Window.Row base w room l₀ range s using (Values; module By)
      module R₁ = U.Window.Row base w room l₁ range (suc s) using (Values; module By)
      module U₀ = Cv.Single l₀ using (complete; module F)
      module U₁ = Cv.Single l₁ using (complete; module F)
      module U₂ = Cv.Single l₂ using (complete; module F)
      k = h + base
    module From (u : F₀.In.Values s) (v : F₁.In.Values (suc s)) (z : F₂.In.Values (2 + s))
      (p : B.Pair.From.Law (2 + h) t s u v) (q : B.Pair.From.Law (suc h) (t .snd) (suc s) v z)
      (low : R₀.Values) (mid : R₁.Values)
      (back : O.Map A.row M.row) (next : O.Map M.row D.row) (r : ℕ) (i : r ≤ w) where
      private
        n = k + r
        module R = Relative.At U₀.F.obs U₁.F.obs U₂.F.obs n using (source)
        module P = Page.Window.Triple.At base w room {h = suc h} {X = X} t n r i refl using (full-dual-complex; equivalence)
        module T₁ = Full.Layer U₁.F.obs (suc n) using (module F)
        module M₁ = AbGroupStr (T₁.F.G .snd)
        two-middle : (α : T₁.F.G .fst) → α M₁.+ α ≡ M₁.0g
        two-middle α = T₁.F.equal _ _ λ x → two (α .fst .fst x)
        a = U₀.complete (2 + n) r i refl
        b = U₁.complete (suc n) r i refl
        c = U₂.complete n r i refl
        module Co = Triple.At.From.Laws U₀.F.obs U₁.F.obs U₂.F.obs range s k w F₀.ample F₁.ample F₂.ample r i a b c u v z (p r i) (q r i) using (chain; read; read-computes)
        module Rev = Reverse.Window.Pair.From base w room {h = 2 + h} {X = X} t range s low mid (suc n) r i refl using (low; high; Chain; square)
        module H₀ = Pull.Window.Row.By base w room (2 + h) l₀ M.Z M.A.k M.A.ample (O.Map.at back) (O.Map.linear back) r i using (pull; on-class)
        module H₁ = Pull.Window.Row.By base w room (suc h) l₁ D.Z D.A.k D.A.ample (O.Map.at next) (O.Map.linear next) r i using (pull; on-class)
        module E = Compute.Window.Row.From base w room (suc h) l₁ range (suc s) F₁.ample v mid r i using (forward; reverse; raw; computes)
        module S = Rows.Window.Triple.From.In base w room range h {X = X} t s u v z p q r i using (read; read-computes)
        module Mᵍ = AbGroupStr (O.Row.Gr M.row r .snd)
        h₀ = O.Map.at back r i
        h₁ = O.Map.at next r i
        d₀ = O.Map.at P₀.d r i
        d₁ = O.Map.at P₁.d r i
      RawHomotopy : Type₀
      RawHomotopy = (x : O.Row.Gr M.row r .fst) →
        d₁ .fst (h₁ .fst x) Mᵍ.+ h₀ .fst (d₀ .fst x) ≡ E.raw .fst x Mᵍ.+ x
      module With (chain : Rev.Chain) (homotopy : RawHomotopy) where
        private
          module Trans = Hom.At.From.With U₀.F.obs U₁.F.obs U₂.F.obs n a b c h₀ h₁ E.raw homotopy
            H₀.pull H₁.pull (λ α → E.reverse .fst (E.forward .fst α)) H₀.on-class H₁.on-class E.computes using (square)
          K : Local.Law.Contraction P.full-dual-complex (λ x → E.reverse .fst (E.forward .fst x))
          Local.Law.Contraction.back K = H₀.pull
          Local.Law.Contraction.next K = H₁.pull
          Local.Law.Contraction.square K = Trans.square
          module Result = Inject.At.With range r s R.source P.full-dual-complex P.equivalence Co.chain Rev.low Rev.high (Rev.square chain) two-middle K using (injective)
        abstract
          injective : isInjective S.read
          injective = subst isInjective (sym (S.read-computes ∙ Co.read-computes)) Result.injective
