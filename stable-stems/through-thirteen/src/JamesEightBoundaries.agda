{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesEightBoundaries where

-- The eight classes of the twelfth suspension kernel on S⁴
-- stay distinct in the comparison fibre. Retain the actual
-- family for the next exact sequence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq; equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.TorsionTransfer using (module Torsion)
open import ThreeByThree using (send; Period)
open import UnstableClient using (quaternionic)
open import TwelfthBinary using (D)
open import TwelfthFourthTest using (A; E; module Values)
open import TwelfthQuaternionicTest using (B; E₃; post; read; first; on-susp; C)
open import TwelfthThreeAxes using (axes; mono; two)
open import TwelfthThreePeriod using (module Halves)
open import TwelfthThirdBound using (Kernel; same)
import TwelfthFiveChart as Five
import SevenClassification as Seven
import SevenLiftDeath
import SeventhDetection as Low
import MuClassification as M
import SixClassification as Six
import SplitKernel
open IsGroupHom

open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms using (isInjective; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isInjective→isMono)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import FiveFibre using (James; Agreement)
open import SevenFibreHopf using (module Adj)
import TwelfthQuaternionicTest as Q

private
  e = fst (quaternionic 14)
  f = GroupEquiv→GroupHom (quaternionic 14)
  module X = GroupStr (snd A)
  module Y = GroupStr (snd C)

  module With (c : M.Candidate) where
    chart = M.Charts.twelve-three (fst (M.with-representative c))
    seven = Seven.at-seven c
    bit : fst M.C₂ → fst B
    bit u = fst (fst seven) (GroupStr.1g (snd Six.P) , u)
    plane : fst M.K → fst D
    plane w = fst axes (fst (fst chart) w)
    value : fst Six.P → fst A
    value (u , w) = fst e (bit u , plane w)

    abstract
      dies : (u : fst M.C₂) → isInKer read (fst post (bit u))
      dies = ℤ/2-elim {A = λ u → isInKer read (fst post (bit u))}
        (cong (λ b → fst read (fst post b)) (pres1 (snd seven))
           ∙ pres1 (snd (compGroupHom post read)))
        (cong (λ b → fst read (fst post b)) (Seven.extra c)
           ∙ first _ ∙ SevenLiftDeath.killed)

      in-kernel : (z : fst Six.P) → isInKer E (value z)
      in-kernel (u , w) = Five.exact _ (pres· (snd read) (fst post (bit u)) (fst E₃ (plane w))
        ∙ cong₂ Y._·_ (dies u) (on-susp (plane w)) ∙ Y.·IdR _)

      period : (z : fst Six.P) → Period 4 A (value z)
      period (u , w) = multiply A (value (u , w)) 2 2 ∙ cong (pos 2 ℤ[ A ]·_) t ∙ rUnitℤ· A (pos 2)
        where
        t : Period 2 A (value (u , w))
        t = send {n = 2} f (bit u , plane w) (≡-× (Values.binary (bit u)) (two (fst (fst chart) w)))

      unique : (u v : fst Six.P) → value u ≡ value v → u ≡ v
      unique (a , x) (b , y) r =
        let q = isoFunInjective (equivToIso e) (bit a , plane x) (bit b , plane y) r
        in ≡-× (cong snd (isoFunInjective (equivToIso (fst seven))
            (GroupStr.1g (snd Six.P) , a) (GroupStr.1g (snd Six.P) , b) (cong fst q)))
          (isoFunInjective (equivToIso (fst chart)) x y
            (mono {fst (fst chart) x} {fst (fst chart) y} (cong snd q)))

    entry : Fin 8 → Kernel
    entry i = let z = Iso.inv SplitKernel.code i in value z , period z , in-kernel z

    abstract
      cancel : {i j : Fin 8} → entry i ≡ entry j → i ≡ j
      cancel {i} {j} q = sym (Iso.sec SplitKernel.code i)
        ∙ cong (Iso.fun SplitKernel.code) (unique (Iso.inv SplitKernel.code i)
          (Iso.inv SplitKernel.code j) (cong fst q)) ∙ Iso.sec SplitKernel.code j

module At (h : James) (p : Agreement h) where
  module J = Q.Test.On h p
  module F = J.V.F
  module L = Halves J.include J.divide
  module U = Torsion A (π'-comm 14 {A = S₊∙ 4}) 4
  module B₉ = Adj (S₊∙ 8) 16
  d = compGroupHom B₉.down (F.B→fib 15)
  K = π'Gr 15 F.fib
  private
    restrict : GroupHom U.group K
    fst restrict x = fst J.include (fst x)
    snd restrict = makeIsGroupHom λ x y → pres· (snd J.include) (fst x) (fst y)
    abstract
      injective : isInjective restrict
      injective (x , t) q = Σ≡Prop (λ _ → S.squash₂ _ _) (L.trivial 2 x t q)

  module For (c : M.Candidate) where
    module V = With c
    label : Fin 8 → fst K
    label i = fst J.include (fst (V.entry i))

    abstract
      distinct : {i j : Fin 8} → label i ≡ label j → i ≡ j
      distinct {i} {j} t = V.cancel {i} {j} (same (cong fst (isInjective→isMono restrict injective
        {fst (V.entry i) , fst (snd (V.entry i))} {fst (V.entry j) , fst (snd (V.entry j))} t)))

      covered : (i : Fin 8) → isInIm d (label i)
      covered i = T.map (λ { (v , t) → fst B₉.up v ,
        cong (fst (F.B→fib 15)) (Iso.ret (fst B₉.adj) v) ∙ t })
        (F.Ker-fib→A⊂Im-B→fib 15 _ (T.rec (S.squash₂ _ _)
          (λ { (z , r) → cong (fst (F.fib→A 15)) (sym r) ∙ J.B.zero 15 z })
          (J.boundary (fst (V.entry i)) (snd (snd (V.entry i))))))
