{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthZetaDetector where

-- On S⁶ postcomposition by ν sees the parity of the eleventh stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
import Cubical.Data.Empty as Empty
open import LowProducts using (ν)
open import ThreeByThree using (send; Period)
open import StemSeven.FourthStem using () renaming (q to hopf)
open import StemSeven.Cyclic120 using (module Chart)
open import SuspensionComposition using (module Post)
open import ChosenCharts using (module All)
open import RimProjection using (complete)
open import FourteenOddDouble using (A₅; E₄; E₅)
import FourteenFifthKernelMark as Mark
import FourteenFifthKernel as K
import FourteenFifthSurvivor as Survivor
import FifthFirstParity as Lower
import FourteenFifthBinary as Axis
import ElevenSevenKernel as D
import ZetaDescent as Z
import ParityHalving
open import SplitKernel using (C₂; Klein; e₁)
open import StemThree.TwoPrimaryReadout using (multiply)
open Sum using (_⊎_; inl; inr)
open IsGroupHom
open S using (∣_∣₂)

Y = π'Gr 19 (S₊∙ 9)
post = π'∘∙Hom 19 (ν 1)

private
  module A = GroupStr (snd A₅)
  module B = GroupStr (snd Mark.Bit.group)
  module C = GroupStr (snd C₂)
  module P = Axis.P
  module L = ParityHalving.At C₂ 251
  module V = Chart 503 P.N idGroupEquiv
  module Bit = Chart 1 C₂ idGroupEquiv
  chart = All.eighteen-seven complete
  top = π'∘∙Hom 17 hopf
  forward = compGroupHom (GroupEquiv→GroupHom chart) D.double
  b = fst Axis.binary

  abstract
    natural : (v : fst P.Whole) → fst Mark.up (fst Axis.map v) ≡
      pos 15 ℤ[ FourteenOddDouble.A₆ ]· fst post (fst forward v)
    natural v = homPresℤ· E₅ (fst E₄ (fst top u)) (pos 15)
      ∙ cong (pos 15 ℤ[ FourteenOddDouble.A₆ ]·_) (Post.natural 17 6 3 hopf 2 u)
      where
      u : fst D.A
      u = fst (fst chart) v

    test : (x : fst Mark.Bit.group) → isInKer Mark.up x →
      snd (invEq b x) ≡ C.1g
    test x e = T.rec (C.is-set _ _) choose (K.kernel (fst x) e)
      where
      choose : (fst x ≡ A.1g) ⊎ (fst x ≡ K.z) → snd (invEq b x) ≡ C.1g
      choose (inl p) = cong (λ u → snd (invEq b u))
        (kerGroup≡ Mark.Bit.scale p ∙ sym (pres1 (snd Axis.binary)))
        ∙ cong snd (retEq b (GroupStr.1g (snd Klein)))
      choose (inr p) = cong (λ u → snd (invEq b u))
        (kerGroup≡ Mark.Bit.scale (p ∙ sym Survivor.detected) ∙ Lower.first)
        ∙ cong snd (retEq b e₁)

    event : (v : fst P.Whole) → isInKer post (fst forward v) → fst P.parity (snd v) ≡ C.1g
    event v t = sym (cong snd (retEq b (fst P.reduce v)))
      ∙ cong (λ u → snd (invEq b u)) (sym (Axis.Mark.formula v))
      ∙ test (fst Axis.map v) (natural v ∙ cong (pos 15 ℤ[ FourteenOddDouble.A₆ ]·_) t
        ∙ rUnitℤ· FourteenOddDouble.A₆ (pos 15))

  proj₁ : GroupHom P.Whole C₂
  proj₁ = fst , makeIsGroupHom λ _ _ → refl
  proj₂ : GroupHom P.Whole P.N
  proj₂ = snd , makeIsGroupHom λ _ _ → refl

  abstract
    period : (v : fst P.Whole) → fst P.parity (snd v) ≡ C.1g → Period 252 P.Whole v
    period (a , x) p = ≡-×
      (homPresℤ· proj₁ (a , x) (pos 252) ∙ multiply C₂ a 126 2 ∙ cong (pos 126 ℤ[ C₂ ]·_) (Bit.period a) ∙ rUnitℤ· C₂ (pos 126))
      (homPresℤ· proj₂ (a , x) (pos 252) ∙ cong (pos 252 ℤ[ P.N ]·_) (sym (cong snd (snd r)))
        ∙ sym (multiply P.N (snd (fst r)) 252 2) ∙ V.period (snd (fst r)))
      where
      r : Σ[ w ∈ fst P.Whole ] pos 2 ℤ[ P.Whole ]· w ≡ (C.1g , x)
      r = L.half (C.1g , x) (≡-× refl p)

abstract
  detects : (z : fst Y) → isInKer post z → Period 252 Y z
  detects z e = T.rec (S.squash₂ _ _) (λ { (v , t) → from v t }) (Z.onto-double z)
    where
    from : (v : fst D.A) → fst D.double v ≡ z → Period 252 Y z
    from v t = cong (pos 252 ℤ[ Y ]·_) (sym q)
      ∙ send {n = 252} forward u (period u (event u (cong (fst post) q ∙ e)))
      where
      u : fst P.Whole
      u = invEq (fst chart) v
      q : fst forward u ≡ z
      q = cong (fst D.double) (secEq (fst chart) v) ∙ t
