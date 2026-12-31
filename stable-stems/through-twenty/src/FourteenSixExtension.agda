{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenSixExtension where

-- The only possible extension ambiguity is on the ση² lift.
open import Cubical.Foundations.Prelude hiding (Cube; lift)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; invGroupEquiv; compGroupHom; makeIsGroupHom)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import SplitKernel using (Klein)
open import FourteenOddDouble using (A₆; E₅)
open import FourteenthFiveDescent using (H)
import FourteenthSixAxis as Axis
import SixJames
import MuClassification as M
open IsGroupHom

open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import StemSeven.TorsionTransfer using (Comm)
open import FourteenFifthBounds using (six)
open import FourteenSixBinaryBound using (module Four; include; bound)
open import SplitKernel using (e₁; e₂; a₁; a₂; Cube)
open import PlaneExtension using (Line)
open import SixHopfParity using (module L)
import SixFourthFibre
import SixthCubeInvolution as CubeLift
import NineClassification as N
import MuProduct as Mu
import PlaneExtension as Ext
import FifthFirstParity as Lower
import FourteenFifthSurvivor as Kernel
import Cubical.HITs.SetTruncation as ST

Binary = Four.group
a₀ = Axis.axis
a = pos 3 ℤ[ A₆ ]· a₀
y = fst E₅ (fst Lower.second)
Live = ¬ Period 6 A₆ a₀

private
  module A = GroupStr (snd A₆)
  module B = GroupStr (snd Binary)
  comm : Comm Binary
  comm x y = kerGroup≡ Four.scale (π'-comm 18 {A = S₊∙ 6} (fst x) (fst y))

  abstract
    lift-two : (x : fst A₆) → Period 2 A₆ x → Period 4 A₆ x
    lift-two x p = multiply A₆ x 2 2 ∙ cong (pos 2 ℤ[ A₆ ]·_) p ∙ rUnitℤ· A₆ (pos 2)

    period-a : Period 4 A₆ a
    period-a = sym (multiply A₆ a₀ 4 3) ∙ six a₀

    period-y : Period 2 A₆ y
    period-y = send {n = 2} E₅ (fst Lower.second) (snd Lower.second)

    project : (z : fst Binary) → Period 2 A₆ (fst z) → Period 2 Binary z
    project z p = kerGroup≡ Four.scale (homPresℤ· include z (pos 2) ∙ p)

axis : fst Binary
axis = a , period-a
bottom : fst Binary
bottom = y , lift-two y period-y

abstract
  nonzero : ¬ (bottom ≡ B.1g)
  nonzero t = Kernel.survivor (cong fst t)

  live : Live → ¬ Period 2 Binary axis
  live p t = p (multiply A₆ a₀ 2 3 ∙ sym (homPresℤ· include axis (pos 2)) ∙ cong fst t)

  order : Period 4 Binary axis
  order = kerGroup≡ Four.scale (homPresℤ· include axis (pos 4) ∙ period-a)

module At (h : SixJames.James) (p : SixJames.Agreement h) (c : M.Candidate) where
  private
    module J = SixFourthFibre.On h p using (module D)
    module Low = L.With h J.D.j (λ _ → refl) 18 using (annihilate)
    e = N.stable c
    coords = compGroupHom (H h) (GroupEquiv→GroupHom (invGroupEquiv e))
    pair : GroupHom Cube Klein
    pair = (λ u → fst u , fst (snd u)) , makeIsGroupHom λ _ _ → refl
    read = compGroupHom coords pair

  H₂ = compGroupHom include read

  abstract
    second : fst H₂ axis ≡ e₂
    second = homPresℤ· read a₀ (pos 3)
      ∙ cong (pos 3 ℤ[ Klein ]·_) (cong (λ u → fst pair (invEq (fst e) u))
          (Axis.At.detected h p ∙ sym (Mu.sigma-axis c))
          ∙ cong (fst pair) (retEq (fst e) a₂))

    zero : isInKer H₂ bottom
    zero = cong (fst (compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) pair))
      (Low.annihilate (fst Lower.second)) ∙ pres1 (snd (compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) pair))

  module With (z : fst A₆) (hz : fst (H h) z ≡ Mu.ν³) (pz : Period 2 A₆ z) where
    x : fst Binary
    x = z , lift-two z pz
    abstract
      first : fst H₂ x ≡ e₁
      first = cong (λ u → fst pair (invEq (fst e) u)) (hz ∙ sym (Mu.cube-axis c))
        ∙ cong (fst pair) (retEq (fst e) a₁)

    private
      module E = Ext.At comm bound H₂ x axis (project x pz) order first second
        using (module Cyclic; module Split)
    module Cyclic (t : Live) = E.Cyclic (live t)
    module Split (t : Period 6 A₆ a₀) = E.Split
      (project axis (sym (multiply A₆ a₀ 2 3) ∙ t)) bottom (project bottom period-y) zero nonzero

abstract
  cyclic : Live → T.∥ GroupEquiv Line Binary ∥₁
  cyclic t = T.rec2 T.squash₁ (λ { (h , p) c → T.map
    (λ { (z , hz , pz) → At.With.Cyclic.chart h p c z hz pz t }) (CubeLift.On.realize h p) })
    SixJames.extension M.exists

  split : Period 6 A₆ a₀ → T.∥ GroupEquiv Cube Binary ∥₁
  split t = T.rec2 T.squash₁ (λ { (h , p) c → T.map
    (λ { (z , hz , pz) → At.With.Split.chart h p c z hz pz t }) (CubeLift.On.realize h p) })
    SixJames.extension M.exists
