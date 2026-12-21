{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimCrossTest where

-- A cyclic readout on the cofiber of the two axes rules out a null
-- suspension of the marked class on S⁴. The input is purely relative.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Int using (ℤ; pos)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedFun)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import RimPairConnected using (F; module Pair; connected)
open import RimSphere using (module M)
open import StemSeven.TorsionTransfer using (inverse)
import StemSeven.JamesReading as J
open import MixedSeventeen using (module MixedExcision)
open MixedExcision using (b)
open import FourthReflection using (enter)
open import ThirteenAlphaBeta using (αβ)
open import AlphaBetaRise using (first; first-three)
import ThirteenFourthTest
import RimPairProjection
import RimWedge as W
import RimDirection
import RimCrossOrder
import RimCrossPeriod
import RimCrossCover
open IsGroupHom

private
  G = π'Gr 16 (S₊∙ 4)
  change = π'∘∙Hom 16 J.identity
  i = M.Q.A→B 16
  p = M.Q.fib→A 16
  abstract
    via : (x : fst G) → fst i x ≡ fst change (fst enter x)
    via = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
      (cong (_∘∙ u) (ΣPathP (refl , lUnit (snd M.bottom)))
        ∙ ∘∙-assoc J.identity b u)

    to-apex : αβ ≡ 1π' 28 → isInKer i first
    to-apex t = via first ∙ cong (fst change) (transport (sym ThirteenFourthTest.test) t)
      ∙ pres1 (snd change)

module Detection (v : S₊∙ 10 →∙ F) where
  module A = RimPairProjection.On v
  h = π'∘∙Hom 16 (Pair.f v)
  Covers = (y : π' 17 F) → isInIm h (pos 8 ℤ[ π'Gr 16 F ]· y)

  -- If the octuple of a lift comes from the wedge, twice that wedge
  -- class maps to the original element because 2 · 8 ≡ 1 modulo 3.
  abstract
    exclude : (y : π' 17 F) → fst p y ≡ first → isInIm h (pos 8 ℤ[ π'Gr 16 F ]· y) → ⊥
    exclude y e = T.rec isProp⊥ λ { (x , t) → A.exclude (pos 2 ℤ[ W.V ]· x)
      (homPresℤ· A.read x (pos 2) ∙ cong (pos 2 ℤ[ G ]·_)
        (cong (fst p) t ∙ homPresℤ· p y (pos 8) ∙ cong (pos 8 ℤ[ G ]·_) e)
        ∙ snd (inverse 3 8 2 5 refl) G first first-three) }

    detects : Covers → αβ ≡ 1π' 28 → ⊥
    detects cover t = T.rec isProp⊥ (λ { (y , e) → exclude y e (cover y) })
      (M.Q.Ker-A→B⊂Im-fib→A 16 first (to-apex t))

Cone : (S₊∙ 10 →∙ F) → Pointed₀
Cone v = P.cofib∙ (fst (Pair.f v))

module At (v : S₊∙ 10 →∙ F) (cw : isConnectedFun 13 (fst (Pair.f v)))
    (D : Group₀) (d : GroupHom (π'Gr 16 (Cone v)) D)
    (kernel : (x : π' 17 (Cone v)) → isInKer d x → pos 2 ℤ[ π'Gr 16 (Cone v) ]· x ≡ 1π' 17)
    (a : fst D) (line : (x : π' 17 (Cone v)) →
      T.∥ Σ[ k ∈ ℤ ] pos 4 ℤ[ D ]· fst d x ≡ k ℤ[ D ]· a ∥₁) where

  private
    module R = RimCrossCover.At (Pair.f v) connected cw RimDirection.Relative.z
      RimCrossOrder.infinite (RimCrossPeriod.kernel (Pair.f v))
    module K = R.With D d kernel a line

  abstract
    cover : (y : π' 17 F) → isInIm (π'∘∙Hom 16 (Pair.f v)) (pos 8 ℤ[ π'Gr 16 F ]· y)
    cover = K.cover

    nonzero : αβ ≡ 1π' 28 → ⊥
    nonzero = Detection.detects v cover
