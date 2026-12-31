{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenBinaryHopf where

-- A class of order two in π₂₁(S⁷) has zero primary Hopf invariant.
-- This tests divisibility geometrically, without choosing generators
-- of the unknown group on S⁷.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import StableStems.Range using (module Stem)

private module MooreUnitHigh where
  -- A class of period two lifts to a map out of the Moore space.
  -- Looping the bottom James boundary kills this map, up to the
  -- odd-order error term, so the Moore double detects its Hopf class.

  open import Cubical.HITs.Sn using (S₊∙)
  open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import LoopSquareNatural using (loop-ext)

  private module MooreUnitObstruction where
    -- The two-cell sequence kills the odd-order error term and turns the
    -- geometric double into a divisibility test on an η-composite.
    open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
    open import Cubical.Data.Nat using (zero)
    open import Cubical.HITs.Susp using (ΩSuspAdjointIso)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.TorsionTransfer using (two)
    open import SuspendedEtaChain using (η₃)
    open import SuspendedClasses using (normalize; up∙; compose)
    open import LowMooreAdjoint using (up; s; natural; up-zero)
    open import SuspendedCofiber using (module Additivity)
    open import LoopSquare using (module On)
    open import MooreUnitSpaces using (M; i; q; module IntoLoop)
    import MooreUnitSpaces as U
    import MooreUnitPair as P
    import MooreUnitAction
    open ST using (∣_∣₂)
    open IsGroupHom

    module Odd (Y : Pointed₀) (low : (x : π' 19 Y) → pos 3 ℤ[ π'Gr 18 Y ]· x ≡ 1π' 19)
      (high : (x : π' 20 Y) → pos 3 ℤ[ π'Gr 19 Y ]· x ≡ 1π' 20) where
      private
        module A = U.On (Ω Y)
        a = Additivity.step 17 Y
        b = Additivity.step 18 Y
        l = ST.setTruncIso (ΩSuspAdjointIso {A = S₊∙ 18} {B = Y})
        r = ST.setTruncIso (ΩSuspAdjointIso {A = S₊∙ 19} {B = Y})
        L = π'Gr 17 (Ω Y)
        R = π'Gr 18 (Ω Y)
        abstract
          three : (x : fst L) → pos 3 ℤ[ L ]· x ≡ 1π' 18
          three x = isoFunInjective l _ _ (homPresℤ· a x (pos 3) ∙ low _ ∙ sym (pres1 (snd a)))
          divide : (x : fst R) → pos 2 ℤ[ R ]· (pos 2 ℤ[ R ]· x) ≡ x
          divide x = snd (two 1) R x (isoFunInjective r _ _
            (homPresℤ· b x (pos 3) ∙ high _ ∙ sym (pres1 (snd b))))

      abstract
        vanishes : (w : M 7 →∙ Ω Y) → ∣ w ∣₂ ≡ ∣ const∙ _ _ ∣₂
        vanishes w = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
          ∙ A.killed v (pos 2 ℤ[ R ]· v) (divide v) })
          (IntoLoop.factor Y ∣ w ∣₂ (sym (snd (two 1) L _ (three (A.image ∣ w ∣₂)))
            ∙ cong (pos 2 ℤ[ L ]·_) (A.obstruction ∣ w ∣₂) ∙ rUnitℤ· L (pos 2)))

    η = Stem.suspend 1 η₃
    private
      module A = U.On (Ω (S₊∙ 11)) using (divisible)
      F = Additivity.step 18 (S₊∙ 11)
      normalize-η : up∙ 8 (η 8) ≡ η 16
      normalize-η = cong (up∙ 7) (normalize 11 (η 8))
        ∙ cong (up∙ 6) (normalize 12 (η 9))
        ∙ cong (up∙ 5) (normalize 13 (η 10))
        ∙ cong (up∙ 4) (normalize 14 (η 11))
        ∙ cong (up∙ 3) (normalize 15 (η 12))
        ∙ cong (up∙ 2) (normalize 16 (η 13))
        ∙ cong (up∙ 1) (normalize 17 (η 14))
        ∙ cong (up∙ 0) (normalize 18 (η 15))

      abstract
        switch : (g : M 7 →∙ Ω (S₊∙ 11)) →
          g ∘∙ up∙ 7 P.switch ≡ ((g ∘∙ i 7) ∘∙ up∙ 7 (η 8)) ∘∙ q 7
        switch g = cong (g ∘∙_) (compose 7 (P.bottom ∘∙ η 8) P.top
            ∙ cong (_∘∙ q 7) (compose 7 P.bottom (η 8)))
          ∙ sym (∘∙-assoc g (i 7 ∘∙ up∙ 7 (η 8)) (q 7))
          ∙ cong (_∘∙ q 7) (sym (∘∙-assoc g (i 7) (up∙ 7 (η 8))))

    module Detect (shift : P.Shift) (nine : (x : fst (Stem.G 9 0)) → pos 2 ℤ[ Stem.G 9 0 ]· x ≡ 1π' 20)
      (faithful : (w : S₊∙ 19 →∙ S₊∙ 11) → ∣ w ∘∙ η 16 ∣₂ ≡ 1π' 20 → ∣ w ∣₂ ≡ 1π' 19) where
      abstract
        reflects : (g : M 7 →∙ Ω (S₊∙ 11))
          → ∣ On.square (S₊∙ 11) ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂ → ∣ g ∘∙ i 7 ∣₂ ≡ 1π' 18
        reflects g p = isoFunInjective (ST.setTruncIso ΩSuspAdjointIso) _ _
          (faithful (up (g ∘∙ i 7)) (sym (cong ∣_∣₂ (natural (g ∘∙ i 7) (up∙ 7 (η 8))
            ∙ cong (up (g ∘∙ i 7) ∘∙_) normalize-η)) ∙ T.rec (ST.squash₂ _ _)
            (λ { (v , t) → cong (fst F) (sym t) ∙ homPresℤ· F v (pos 2) ∙ nine (fst F v) })
            (A.divisible ∣ (g ∘∙ i 7) ∘∙ up∙ 7 (η 8) ∣₂
              (sym (cong ∣_∣₂ (switch g)) ∙ sym (MooreUnitAction.shifted shift 7 g) ∙ p)))
            ∙ sym (cong ∣_∣₂ up-zero))

  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import HopfInvariantOne.Geometry.FiberSquareNaturality using (projection; boundary)
  open import SevenFibreHopf using (James)
  open import SixBoundaryBasis using (Spans; I₁₁; id₁₁; e; unit; recover)
  open import SixBoundaryDetection using (module L; module Test)
  open import MooreUnitSpaces using (M; i; dim; module On)
  open MooreUnitObstruction using (module Odd; module Detect; η)
  import TripleJamesTest as J
  import DoubleBoundary as D
  import MooreUnitPair as P
  open ST using (∣_∣₂)

  module Over (shift : P.Shift) (nine : (x : fst (Stem.G 9 0)) → pos 2 ℤ[ Stem.G 9 0 ]· x ≡ 1π' 20)
    (faithful : (w : S₊∙ 19 →∙ S₊∙ 11) → ∣ w ∘∙ η 16 ∣₂ ≡ 1π' 20 → ∣ w ∣₂ ≡ 1π' 19)
    (h : James) (j : S₊∙ 6 →∙ fiber∙ h)
    (low : (x : π' 19 (fiber∙ j)) → pos 3 ℤ[ π'Gr 18 (fiber∙ j) ]· x ≡ 1π' 19)
    (high : (x : π' 20 (fiber∙ j)) → pos 3 ℤ[ π'Gr 19 (fiber∙ j) ]· x ≡ 1π' 20)
    (v : S₊∙ 11 →∙ S₊∙ 6) (mark : ∣ j ∘∙ v ∣₂ ≡ ∣ boundary h ∘∙ e ∣₂) (span : Spans ∣ v ∣₂)
    (k : L.James) (twice : isInIm (L.H k 9) (pos 2 ℤ[ I₁₁ ]· id₁₁)) where
    open J.At h 17
    module U = On (Ω (Ω (Ω (S₊∙ 7)))) using (extend; image)
    private
      module V = Detect shift nine faithful using (reflects)
      module O = Odd (fiber∙ j) low high using (vanishes)

      module At (x : M 7 →∙ Ω (Ω (Ω (S₊∙ 7)))) (g : M 7 →∙ S₊∙ 10) where
        s = unit ∘∙ g
        open D.Over h j e v mark s using (r; b; obstruction)
        abstract
          small : ∣ r ∣₂ ≡ ∣ f ∘∙ x ∣₂ → ∣ b ∣₂ ≡ ∣ const∙ _ _ ∣₂
          small p = T.rec (ST.squash₂ _ _) (λ { (w , t) → sym t
            ∙ cong (ST.map (Ω→ (projection j) ∘∙_)) (O.vanishes w)
            ∙ cong ∣_∣₂ (loop-ext (λ _ → snd (Ω→ (projection j)))) })
            (D.lift j b (obstruction T.∣ x , sym p ∣₁))

          bottom : ∣ r ∣₂ ≡ ∣ f ∘∙ x ∣₂ → fst L (U.image ∣ x ∣₂) ≡ 1π' 18
          bottom p = cong ∣_∣₂ (sym (∘∙-assoc f x (i 7))) ∙ cong (ST.map (_∘∙ i 7)) (sym p)
            ∙ cong ∣_∣₂ (∘∙-assoc (Ω→ e) s (i 7))
            ∙ cong (fst (π'∘∙Hom 17 (Ω→ e))) (V.reflects s (Test.forces k g twice v span (small p)))
            ∙ IsGroupHom.pres1 (snd (π'∘∙Hom 17 (Ω→ e)))

      abstract
        vanishes : (x : ST.∥ M 7 →∙ Ω (Ω (Ω (S₊∙ 7))) ∥₂) → fst L (U.image x) ≡ 1π' 18
        vanishes = ST.elim (λ _ → ST.isSetPathImplicit) λ x →
          T.rec (ST.squash₂ _ _) (λ { (g , p) → At.bottom x g p }) (recover (dim 7) (f ∘∙ x))

    abstract
      kernel : (z : fst A.A) → pos 2 ℤ[ A.A ]· z ≡ 1π' 21 → isInKer F z
      kernel z p = T.rec (ST.squash₂ _ _) (λ { (x , q) → cong (fst F) (sym (Iso.sec A.a z))
        ∙ compare (A.low z) ∙ cong B.high (cong (fst L) (sym q) ∙ vanishes x) ∙ B.zero })
        (U.extend (A.low z) (A.reflects z p))

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import StableStems.Vanishing using (fifth-stem)
open import LowProducts using (η)
open import ThreeByThree using (send; Period)
open import SpectrumCharts using (from-base)
open import SpectrumPairings using (read; read-class)
open import NineSpectrum using (module EtaRight) renaming (η to eta-class)
open import NineSpectrumCone using (multiply)
open import SevenFibreHopf using (H)
open import SevenRestriction using (encode; u)
open import FourteenthSixDescent using (A₇)
import FourteenthSixDescent as J
import JamesCupLift
import SixthFibre
import SixthMooreTwenty as M
import SixthMooreInclusion
import NineClassification as N
import NineDecomposables as Z
import SixJames
import SixHopfParity

import MooreUnitResult as R
open IsGroupHom
open ST using (∣_∣₂)

private
  module Cup = JamesCupLift.At 4 using (Agreement; James)
  module X = GroupStr (snd Z.X)
  e = read 8 1 1
  F₂ = ℤGroup/ 2
  bit : (x : fst F₂) → Period 2 F₂ x
  bit = ℤ/2-elim {A = Period 2 F₂} refl refl
  abstract
    nine : (x : fst (Stem.G 9 0)) → Period 2 (Stem.G 9 0) x
    nine x = T.rec (ST.squash₂ _ _) (λ c →
      let u = invEq (fst c) x in
      cong (pos 2 ℤ[ Stem.G 9 0 ]·_) (sym (secEq (fst c) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom c) u
        (≡-× (bit (fst u)) (≡-× (bit (fst (snd u))) (bit (snd (snd u)))))) (N.classified 0)

    faithful : (w : S₊∙ 19 →∙ S₊∙ 11) → ∣ w ∘∙ η 16 ∣₂ ≡ 1π' 20 → ∣ w ∣₂ ≡ 1π' 19
    faithful w p = let x = invEq (fst e) ∣ w ∣₂ in
      sym (secEq (fst e) ∣ w ∣₂) ∙ cong (fst (fst e))
        (Z.injective {x} {X.1g}
          (EtaRight.evaluate x eta-class w (η 15) (secEq (fst e) ∣ w ∣₂)
            (read-class 1 8 15 (η 0)) ∙ cong (fst (fst (from-base 9 0))) p
            ∙ pres1 (snd (from-base 9 0)) ∙ sym (pres1 (snd multiply))))
        ∙ pres1 (snd e)

module At (h : Cup.James) (p : Cup.Agreement encode u h) where
  private
    open SixthFibre.On h p using (module D; module G)
    module B = R.Entry.Basis h p using (choose; spans)
    module V = SixthMooreInclusion.At h p using (comparison)
    K = π'Gr 19 G.fib
    abstract
      three : (x : fst K) → Period 3 K x
      three x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
        T.rec (ST.squash₂ _ _) (λ { (a , s) → cong (pos 3 ℤ[ K ]·_) (sym s)
          ∙ send {n = 3} (π'∘∙Hom 19 v) a (M.period a) }) (post-surjective 19 v t x) }) V.comparison

  abstract
    kernel : (x : fst A₇) → Period 2 A₇ x → isInKer (H h 19) x
    kernel x t = T.rec (ST.squash₂ _ _) (λ { (k , q) → T.rec (ST.squash₂ _ _) (λ { (v , r) →
      MooreUnitHigh.Over.kernel R.shift nine faithful h D.j (J.At.obstruction h p) three v r
        (B.spans (fifth-stem 0) v r) k (SixHopfParity.At.twice k q) x t }) B.choose }) SixJames.extension
