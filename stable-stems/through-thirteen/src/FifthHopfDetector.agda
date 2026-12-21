{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifthHopfDetector where

-- Multiplication by three after stabilizing the Hopf coordinate
-- extracts the binary part of the tenth stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_; idfun∙; ∘∙-idˡ)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ) renaming (_·_ to _*_)
open import Cubical.Data.Int using (ℤ; pos; abs; abs→⊎; abs·)
import Cubical.Data.Nat as Nat
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc; ℤ·≡·; rUnitℤ·)
open import HopfKernel.Brunerie using (module Quaternionic)
open import HopfKernel.WhiteheadSquare using (module Four)
open import StemSeven.FourthStem using (q; chart)
open import StemSeven.TorsionTransfer using (module Torsion)

open import StemThree.TwoPrimaryReadout using (multiply)
open import HopfLiftDesuspension using (suspend-composite-at)
import UnstableQuaternion as Split
import StemSeven.JamesSuspension as S
import StemSeven.EtaPre as Pre
open import TenthDescent using (onto-six)
open import RimSeventeen using (module A; B; D; G; E₃; module U; module Y; e; top; post; tail)
open import TenthSuspensions using () renaming (A to Ten)
open import TenthSplit using (period)
import OddTenth
open import ThreeByThree using (send)
open IsGroupHom

private
  module X = GroupStr (snd (Ten 12))
  three = Torsion.scale (Ten 12) (π'-comm 20 {A = S₊∙ 12}) 3
  detect = compGroupHom OddTenth.stable three

read = compGroupHom top detect

private
  open IsGroupHom
  module W = Quaternionic
  module P = Split.Given q chart 5
  module V = GroupStr (snd W.GΣ)
  module L = GroupStr (snd (π'Gr 5 (S₊∙ 3)))
  H = GroupHom-HopfInvariant-π' 2
  Q = ∣ q ∣₂
  E² = compGroupHom S.first W.E

  -- Compute only the absolute value of the top coefficient of w₄.
  abstract
    coordinates : Σ[ n ∈ ℤ ] Σ[ d ∈ π' 6 (S₊∙ 3) ]
      GroupStr._·_ (snd W.G) (n ℤ[ W.G ]· Q) (fst S.first d) ≡ W.square
    coordinates = let
        a = invEq (fst P.splitting) W.square
        deg = πₙ'Sⁿ-gen-by-idfun 6 (fst a)
        n = fst deg
      in n , snd a , cong (λ z → GroupStr._·_ (snd W.G) z (fst S.first (snd a)))
        (cong (n ℤ[ W.G ]·_) (sym (cong ∣_∣₂ (∘∙-idˡ q)))
        ∙ sym (homPresℤ· P.post ∣ idfun∙ (S₊∙ 7) ∣₂ n) ∙ cong (fst P.post) (sym (snd deg)))
        ∙ sym (P.formula (fst a) (snd a)) ∙ secEq (fst P.splitting) W.square

  module Compute (k : ℤ) (d₀ : π' 6 (S₊∙ 3))
    (expression : GroupStr._·_ (snd W.G) (k ℤ[ W.G ]· Q) (fst S.first d₀) ≡ W.square) where
    weight : abs k ≡ 2
    weight = sym (Nat.·-identityʳ (abs k)) ∙ cong (abs k *_) (sym (S.unit q chart))
      ∙ sym (abs· k (fst H Q)) ∙ cong abs (ℤ·≡· k (fst H Q) ∙ sym (homPresℤ· H Q k)
        ∙ sym (cong₂ (GroupStr._·_ (snd ℤGroup))
          refl (S.first-invariant d₀) ∙ GroupStr.·IdR (snd ℤGroup) _)
        ∙ sym (pres· (snd H) (k ℤ[ W.G ]· Q) (fst S.first d₀)) ∙ cong (fst H) expression) ∙ Four.whitehead-invariant

    abstract
      low : (v : S₊∙ 16 →∙ S₊∙ 6) →
        fst top (fst (Pre.With.At.by v (S₊∙ 4)) (fst S.first d₀)) ≡ U.1g
      low v = helper d₀
        where
        helper : (d : π' 6 (S₊∙ 3)) →
          fst top (fst (Pre.With.At.by v (S₊∙ 4)) (fst S.first d)) ≡ U.1g
        helper = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong (fst top) (sym (cong ∣_∣₂ (suspend-composite-at 5 15 u v)))
            ∙ cong fst (tail ∣ u ∘∙ v ∣₂)

      high : (x : fst B) → fst top (fst A.post x) ≡ x
      high x = cong (fst top) (sym (A.formula x Y.1g
        ∙ cong (GroupStr._·_ (snd G) (fst A.post x)) (pres1 (snd E₃))
        ∙ GroupStr.·IdR (snd G) _)) ∙ cong fst (retEq e _)

      on-susp : (x : π' 16 (S₊∙ 6)) →
        fst top (fst post (fst (suspMapπ'Hom {A = S₊∙ 6} 15) x)) ≡ k ℤ[ B ]· fst (suspMapπ'Hom {A = S₊∙ 6} 15) x
      on-susp = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
        let r = Pre.With.At.by v (S₊∙ 4)
            h = compGroupHom r top in
        cong (fst h) (sym expression) ∙ pres· (snd h) _ _
        ∙ cong₂ U._·_ (homPresℤ· h Q k ∙ cong (k ℤ[ B ]·_) (high ∣ suspMap 15 v ∣₂)) (low v)
        ∙ U.·IdR _

  module Result = Compute (fst coordinates) (fst (snd coordinates)) (snd (snd coordinates))


  abstract
    binary : (x : fst B) → isInKer detect (pos 2 ℤ[ B ]· x)
    binary x = cong (fst three) (homPresℤ· OddTenth.stable x (pos 2))
      ∙ sym (multiply (Ten 12) (fst OddTenth.stable x) 3 2) ∙ period _

    signed : (x : fst B) (k : ℤ) → abs k ≡ 2 → isInKer detect (k ℤ[ B ]· x)
    signed x (pos n) p = cong (λ j → fst detect (pos j ℤ[ B ]· x)) p ∙ binary x
    signed x (Cubical.Data.Int.negsuc n) p = cong (fst detect) (ℤ·-negsuc B n x
      ∙ cong (λ j → U.inv (pos j ℤ[ B ]· x)) p)
      ∙ presinv (snd detect) (pos 2 ℤ[ B ]· x) ∙ cong X.inv (binary x) ∙ GroupTheory.inv1g (Ten 12)

abstract
  high : (x : fst B) → fst top (fst A.post x) ≡ x
  high = Result.high

  doubles : (x : fst G) → isInKer read (pos 2 ℤ[ G ]· x)
  doubles x = cong (fst detect) (homPresℤ· top x (pos 2)) ∙ binary (fst top x)

  square : (v : S₊∙ 16 →∙ S₊∙ 6) → isInKer read (fst (Pre.With.At.by v (S₊∙ 4)) W.square)
  square v = cong (fst detect) (Result.on-susp ∣ v ∣₂)
    ∙ signed ∣ suspMap 15 v ∣₂ (fst coordinates) Result.weight
