{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenSquareLine where

-- The stable κ-coordinate on π₂₅(S¹¹). It annihilates both decomposables
-- ν₁₁ π₂₅(S¹⁴) and π₁₈(S¹¹) σ₁₈. The first is even stably zero.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)

private module LongKernelAxis where
  -- In C₂ₘ × C₂ a nonzero detector vanishing on the first generator
  -- identifies the long axis. Only its midpoint can survive as an involution.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Nat using (ℕ; suc; _+_) renaming (_·_ to _*_)
  open import Cubical.Data.Fin.Base using (Fin; fone; fzero)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  import CyclicAxes
  import SevenSplit
  open IsGroupHom

  module At (n m : ℕ) (size : 2 * m ≡ 2 + n) {A B : Group₀}
    (e : GroupEquiv (DirProd (ℤGroup/ (2 + n)) (ℤGroup/ 2)) A) (f : GroupHom A B)
    (z : fst A) (mark : fst (fst e) (fone , fzero) ≡ z) (zero : isInKer f z)
    (live : ¬ ((x : fst A) → isInKer f x)) where
    module Axis = CyclicAxes.With n 0 e using (module Map; j; right)
    private
      module G = GroupStr (snd A)
      module V = GroupStr (snd B)
      module K = Axis.Map f using (second)
      C = ℤGroup/ (2 + n)
      module Half = SevenSplit.Half (suc n) m size C idGroupEquiv using (values)
      out : GroupHom A C
      out = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e))
        (fst , makeIsGroupHom (λ _ _ → refl))
      inside : GroupHom C A
      inside = compGroupHom ((λ a → a , fzero) ,
        makeIsGroupHom (λ _ _ → ≡-× refl (sym (GroupStr.·IdR (snd (ℤGroup/ 2)) fzero))))
        (GroupEquiv→GroupHom e)

      abstract
        read : (x : fst A) → fst f x ≡ pos (Axis.j x) ℤ[ B ]· fst f Axis.right
        read = K.second (cong (fst f) mark ∙ zero) refl

        short : ¬ isInKer f Axis.right
        short p = live λ x → read x ∙ cong (pos (Axis.j x) ℤ[ B ]·_) p ∙ rUnitℤ· B (pos (Axis.j x))

        restore : (x : fst A) → isInKer f x → x ≡ fst inside (fst out x)
        restore x h = sym (secEq (fst e) x) ∙ cong (fst (fst e)) (≡-× refl
          (bit (snd (invEq (fst e) x)) (sym (read x) ∙ h)))
          where
          bit : (i : Fin 2) → pos (fst i) ℤ[ B ]· fst f Axis.right ≡ V.1g → i ≡ fzero
          bit (0 , _) p = refl
          bit (1 , _) p = Empty.rec (short (sym (V.·IdR _) ∙ p))
          bit (2 , ())

    abstract
      involution : (x : fst A) → isInKer f x → pos 2 ℤ[ A ]· x ≡ G.1g →
        (x ≡ G.1g) ⊎ (x ≡ pos m ℤ[ A ]· z)
      involution x h p with Half.values (fst out x)
        (sym (homPresℤ· out x (pos 2)) ∙ cong (fst out) p ∙ pres1 (snd out))
      ... | inl t = inl (restore x h ∙ cong (fst inside) t ∙ pres1 (snd inside))
      ... | inr t = inr (restore x h ∙ cong (fst inside) t
        ∙ homPresℤ· inside fone (pos m) ∙ cong (pos m ℤ[ A ]·_) mark)

open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.Data.Fin.Base using (fone; fzero; fzero≠fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import StableStems.Range using (module Stem)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import LowProducts using (ν)
import SpectrumCharts
open SpectrumCharts.Products using (image)
open import SuspensionComposition using (iterate; module Post)
open import EighthClassification using (Klein)
open import TenBinaryChart using (σ²₁₁)
open import ThreeByThree using (Period)
open import FourteenTwelfthSplit public using (A₁₁)
open import FourteenSelected public using (twenty-five-eleven)
import FourteenSelected as Choice
import FourteenFromNine
import FourteenStable as Stable
import FourteenthOctonion as O
import FourteenthDescent as D
import BS3OctonionicProjection as Oct
import FourteenDecomposables as Products
import FourteenSpectrumNu as N
import FourteenQuaternionicImage as Q
import StemSeven.EtaPre as Pre

open ST using (∣_∣₂)
open IsGroupHom

Bit = ℤGroup/ 2
square = σ 2 ∘∙ σ 9
first = ∣ square ∣₂
mid = pos 8 ℤ[ A₁₁ ]· first
private
  module Axes = FourteenFromNine.From Choice.choice using (first-eleven)
  second : GroupHom Klein Bit
  second = snd , makeIsGroupHom (λ _ _ → refl)
  project = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv Stable.chart)) second
  up = iterate 24 10 5

test = compGroupHom up project

abstract
  identifies : σ²₁₁ ≡ first
  identifies = cong (fst (iterate 21 7 3)) (cong (fst O.post) (seventh-stem-at-one 6))
    ∙ Post.natural 21 14 7 Oct.projection 3 ∣ σ 6 ∣₂

  mark : fst (fst twenty-five-eleven) (fone , fzero) ≡ first
  mark = Axes.first-eleven ∙ identifies

  killed : isInKer test first
  killed = cong (fst project) (cong (fst up) (sym identifies) ∙ O.mark ∙ sym Stable.square)
    ∙ cong snd (retEq (fst Stable.chart) (fone , fzero))

  nonzero : ¬ ((x : fst A₁₁) → isInKer test x)
  nonzero all = T.rec Empty.isProp⊥ (λ { (v , t) → fzero≠fone {k = 0}
    (sym (all v) ∙ cong (fst project) (t ∙ sym Stable.kappa)
      ∙ cong snd (retEq (fst Stable.chart) (fzero , fone))) }) (D.eleven Stable.κ)

private
  module Line = LongKernelAxis.At 14 8 refl twenty-five-eleven test first mark killed nonzero
    using (involution)
  module Seven = Chart 239 (Stem.G 7 2) (seventh-stem 2) using (generates; generator)
  post = π'∘∙Hom 24 (ν 6)
  pre = Pre.With.At.by (σ 8) (S₊∙ 11)
  E = Stem.stabilize 11 1
  axis = compGroupHom pre test

  abstract
    base : (z : fst (Stem.G 11 0)) → isInKer Q.by-ν z
    base z = sym (N.Out.base (fst Q.by-ν z)) ∙ cong N.Out.down
      (sym (N.nu-action z) ∙ Products.zero-3 N.hopf (image 11 3 z)) ∙ pres1 (snd N.Out.to-base)

abstract
  by-nu : (x : fst (Stem.G 11 1)) → isInKer test (fst post x)
  by-nu x = cong (fst project) (Post.natural 24 13 10 (ν 6) 5 x
    ∙ cong (fst (π'∘∙Hom 29 (ν 11))) (cong (fst (iterate 24 13 5)) (sym (secEq (fst E) x)))
    ∙ base (invEq (fst E) x)) ∙ pres1 (snd project)

  by-sigma : (x : fst (Stem.G 7 2)) → isInKer test (fst pre x)
  by-sigma x = cong (fst axis) (sym (Seven.generates x))
    ∙ homPresℤ· axis Seven.generator (pos (fst (invEq (fst (seventh-stem 2)) x)))
    ∙ cong (pos (fst (invEq (fst (seventh-stem 2)) x)) ℤ[ Bit ]·_)
      (cong (fst axis) (seventh-stem-at-one 2) ∙ killed)
    ∙ rUnitℤ· Bit (pos (fst (invEq (fst (seventh-stem 2)) x)))

  involution : (x : fst A₁₁) → isInKer test x → Period 2 A₁₁ x →
    (x ≡ 1π' 25) ⊎ (x ≡ mid)
  involution = Line.involution
