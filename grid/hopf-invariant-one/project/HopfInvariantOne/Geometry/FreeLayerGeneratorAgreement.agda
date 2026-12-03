{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeLayerGeneratorAgreement where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; _≤_; ≤-trans; ≤SumLeft; ≤SumRight; suc-≤-suc; ≤-sucℕ)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Bool using (true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.AdemRewriting as A
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.ShiftedStableAdmissibleBasis as Slot
import HopfInvariantOne.Geometry.FiniteGradedFreeLayer as Shift
import HopfInvariantOne.Geometry.FiniteFreeLayerGeneratorExtension as E
import HopfInvariantOne.Geometry.FreeLayerNamedCoordinate as Named
import HopfInvariantOne.Geometry.ShiftedFreeLayerWordAction as Word
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op
import HopfInvariantOne.Geometry.GeometricLayerWordCoordinates as Raw

-- Equalities of full row maps may be proved using only the bare
-- coordinates once the two maps already intertwine the same action.
module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) where
    private
      module L = T.Layer layer using (L; k; a; obs; weak; minimum; simple; offset; within; degree)
      module R = Raw.At L.obs (suc L.k) (suc L.k) (suc L.k) L.weak L.minimum L.minimum L.simple L.minimum using (layer; module G)
      H : ℕ → Type₀
      H d = coHomRed d ℤ/2 R.layer
    open EMCoordinates L.L using (count; degree)
    module In (t : ℕ) (b : t ≤ w) where
      private module F = E.Window.Row base w room layer t b using (H; Labels; actual; module To)
      module Cell (i : F.Labels) where
        j : Fin count
        j = i .fst
        v : Slot.Label (degree j) (L.a + t)
        v = i .snd
        g e : ℕ
        g = L.offset j
        e = W.degree (v .fst)
        θ : A.BasisWord e
        θ = v .fst , v .snd .fst , refl
        private
          k n : ℕ
          k = suc (L.k + g)
          n = suc k
          lower : g + e ≡ t
          lower = Shift.Shift.lower L.a g (degree j) t (L.degree j) v .snd .snd
          small : e < n
          small = suc-≤-suc (≤-trans (≤SumRight {n = e} {k = g}) (≤-trans (subst (_≤ w) (sym lower) b) (≤-trans room
            (≤-trans (≤SumRight {n = base} {k = h}) (≤-trans (≤SumLeft {n = L.k} {k = g}) ≤-sucℕ)))))
          out : n + e ≡ L.a + t
          out = cong (_+ e) (L.degree j) ∙ v .snd .snd
          a : Op.At.Free e .fst
          a = Op.At.Sum.basis e θ .fst true
          module N = Named.Window.Row.At base w room layer j using (coordinate)
        geometric : H n → F.H .fst
        geometric z = subst H out (Act.At.On.action k e small a R.layer .fst z)
        coordinate : H n
        coordinate = N.coordinate
        abstract
          generates : geometric coordinate ≡ F.actual i
          generates = Word.At.evaluate R.layer k e small (L.a + t) out θ (degree j) (L.degree j)
            (R.G.P.projection j) (v .snd .snd)
      module Maps (Y : ℕ → AbGroup ℓ-zero)
        (f q : (u : ℕ) (bound : u ≤ w) → AbGroupHom (E.Window.Row.H base w room layer u bound) (Y u))
        (operate : (i : F.Labels) → Y (Cell.g i) .fst → Y t .fst)
        (f-linear : (i : F.Labels) → f t b .fst (Cell.geometric i (Cell.coordinate i)) ≡
          operate i (f (Cell.g i) (L.within (Cell.j i)) .fst (Cell.coordinate i)))
        (q-linear : (i : F.Labels) → q t b .fst (Cell.geometric i (Cell.coordinate i)) ≡
          operate i (q (Cell.g i) (L.within (Cell.j i)) .fst (Cell.coordinate i))) where
        abstract
          agree : ((j : Fin count) → let g = L.offset j ; z = Named.Window.Row.At.coordinate base w room layer j in
            f g (L.within j) .fst z ≡ q g (L.within j) .fst z) →
            (x : F.H .fst) → f t b .fst x ≡ q t b .fst x
          agree bare = F.To.agree (Y t) (f t b) (q t b) λ i →
            cong (f t b .fst) (sym (Cell.generates i)) ∙ f-linear i
            ∙ cong (operate i) (bare (Cell.j i)) ∙ sym (q-linear i) ∙ cong (q t b .fst) (Cell.generates i)
