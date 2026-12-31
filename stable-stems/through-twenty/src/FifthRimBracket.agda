{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthRimBracket where

-- The first comparison of adjoining the third James cell with a
-- seventh-stem product. Every value of the indicated Toda bracket
-- generates the image modulo the bottom sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.JamesReading using (module M)
open import StemSeven.TorsionTransfer using (inverse)
open import StableStems.SeventhRange using (projection)
open import MarkedSeventh using (seventh-stem-at-one)
open import ThreeByThree using (send)
open import RimShift using (J₂; G; E₄; module V)
open import FifthRimGenerator using (σ)
open import BetaOne using (α₁)
open import HopfLiftDesuspension using (suspend-composite-at)
import ThirdSquare as Square
import RimInjection
import RimSevenComposite
import FifthRimTest
import BetaOne
import CellObstruction
import HigherStems.Toda as Toda
import TodaOrientedBoundary as Boundary
import StemSeven.EtaPre as Pre
open IsGroupHom
open ST using (∣_∣₂)

private
  abstract
    connected : isConnectedFun 3 (fst M.bottom)
    connected = isConnectedFunCancel' (fst M.bottom) (λ _ → tt) 3
      (isConnectedComp (λ _ → tt) (fst M.read) 4
        (isConnected→isConnectedFun 4 (isConnectedPath 4 (isConnectedSubtr 5 1 (sphereConnected 5)) _ _))
        (isConnectedFunSubtr 4 8 _ M.read-connected))
      (isConnected→isConnectedFun 3 (isConnectedSubtr 3 2 (sphereConnected 4)))

    stage : isConnected 3 (typ M.stage)
    stage = isConnectedFun→isConnected 3 (isConnectedFunCancel (fst M.bottom) (λ _ → tt) 2
      (isConnectedFunSubtr 2 1 _ connected)
      (isConnected→isConnectedFun 3 (isConnectedSubtr 3 2 (sphereConnected 4))))

z = projection 0

abstract
  generator : ∣ suspMap 15 z ∣₂ ≡ σ
  generator = sym (seventh-stem-at-one 1)

module At (m : Square.Good) where
  open Square.Good m using (a; kernel; nonzero)
  f = suspMap 5 a
  g = suspMap 8 (α₁ 1)
  h = suspMap 15 z
  module U = Toda.Bracket (M.bottom ∘∙ f) g h

  private
    K = π'Gr 16 (S₊∙ 7)
    t = Pre.With.At.by z (S₊∙ 7)

    abstract
      left : T.∥ U.LeftNull ∥₁
      left = Iso.fun ST.PathIdTrunc₀Iso (CellObstruction.pointed ((M.bottom ∘∙ f) ∘∙ g)
        (CellObstruction.free (RimInjection.b ∘∙ (f ∘∙ g))
          (cong ∣_∣₂ (cong (RimInjection.b ∘∙_) (sym (suspend-composite-at 5 8 a (α₁ 1)))) ∙ kernel)))

      right : T.∥ U.RightNull ∥₁
      right = Iso.fun ST.PathIdTrunc₀Iso (sym (snd (inverse 3 8 2 5 refl) K ∣ g ∘∙ h ∣₂
        (send {n = 3} t ∣ g ∣₂ (send {n = 3} (suspMapπ'Hom {A = S₊∙ 6} 8)
          ∣ α₁ 1 ∣₂ (BetaOne.three 1))))
        ∙ cong (pos 2 ℤ[ K ]·_) (RimSevenComposite.composite z ∣ g ∣₂) ∙ rUnitℤ· K (pos 2))

  abstract
    inhabited : T.∥ U.Candidate ∥₁
    inhabited = U.inhabited left right

    descent : {Z : Group₀} (k : GroupHom G Z)
      (bottom : (x : π' 18 (S₊∙ 4)) → isInKer k (fst E₄ x))
      (x : fst J₂) → U.Member x → isInKer k (fst V.realize x) →
      (y : fst G) → isInKer k y
    descent {Z} k bottom x e zero y = T.rec (GroupStr.is-set (snd Z) _ _)
      (λ { (v , t , p) → FifthRimTest.By.descent z k bottom generator v
        ∣ a ∘∙ α₁ 1 ∣₂ nonzero (t ∙ cong ∣_∣₂ (sym (suspend-composite-at 5 8 a (α₁ 1))))
        (GroupStr.inv (snd J₂) x) (sym p)
        (presinv (snd (compGroupHom V.realize k)) x ∙ cong (GroupStr.inv (snd Z)) zero
          ∙ GroupTheory.inv1g Z) y }) (Boundary.witness 16 M.bottom stage connected f g h x e)
