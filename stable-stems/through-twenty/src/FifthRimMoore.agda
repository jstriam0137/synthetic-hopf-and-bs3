{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthRimMoore where

-- Compose the rim boundary with the suspended retraction and
-- the bottom inclusion of the mod-three Moore space. The resulting
-- map of spaces can be applied directly to Toda representatives.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ThreeByThree using (send; Period)
open IsGroupHom
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.HITs.Susp using (north; suspFun; toSuspPointed)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv; idGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (ℤ·≡·; rUnitℤ·ℤ)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.JamesReading using (module M)
open import StemThree.CyclicCoordinateBound using (modulo; modulo-zero-multiple)
open import HigherStems.ScalarComposition using (degree; pinchMultiple-class)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
open import MooreThirteen using (inc; d; killed) renaming (M to Moore)
open import RimReadout using (j; H; r)
open import RimRetraction using (fold)
open import IteratedReadout using (Ω³; up³; inject³; module Once; module Twice; module Unit)
import RimSphere
import RimReadout
import CyclicResidueTest
import StemSeven.EtaPre as Pre

F = M.Q.fib
Y = Ω M.stage
Z = Ω³ Moore
A = π'Gr 12 (S₊∙ 13)
C = ℤGroup/ 3
p = M.Q.fib→A 9
b = boundary M.bottom
module I = Twice (S₊∙ 11) inc
letter = Ω→ I.read ∘∙ toSuspPointed (S₊∙ 10)
Axis = S₊∙ 10 →∙ F

private
  e = πₙ'Sⁿ≅ℤ 12
  coord = GroupIso→GroupHom e
  abstract
    mod : GroupHom A C
    mod = compGroupHom coord (modulo 2)
  i = π'∘∙Hom 12 inc
  small : (v : fst C) → Period 3 C v
  small = Chart.period 2 C idGroupEquiv
  module Test = CyclicResidueTest.On 2 (idGroupEquiv {G = C}) idGroupHom small

  abstract
    number : (n : ℕ) → Iso.fun (fst (πₙ'Sⁿ≅ℤ n)) ∣ degree n 3 ∣₂ ≡ pos 3
    number n = cong (fst c) (sym (pinchMultiple-class n 3 (idfun∙ (S₊∙ (suc n)))))
      ∙ homPresℤ· c ∣ idfun∙ (S₊∙ (suc n)) ∣₂ (pos 3)
      ∙ cong (pos 3 ℤ[ ℤGroup ]·_) (πₙ'Sⁿ≅ℤ-idfun∙ n) ∙ rUnitℤ·ℤ (pos 3)
      where
      c : GroupHom (π'Gr n (S₊∙ (suc n))) ℤGroup
      c = GroupIso→GroupHom (πₙ'Sⁿ≅ℤ n)

    annihilate : {X : Pointed₀} (n : ℕ) (g : S₊∙ (suc n) →∙ X) →
      ∣ g ∘∙ degree n 3 ∣₂ ≡ 1π' _ → (x : π' (suc n) (S₊∙ (suc n))) →
      isInKer (modulo 2) (Iso.fun (fst (πₙ'Sⁿ≅ℤ n)) x) → isInKer (π'∘∙Hom n g) x
    annihilate {X} n g t x z = let k , l = modulo-zero-multiple 2 (fst c x) z in
      cong (fst h) (isoFunInjective (fst (πₙ'Sⁿ≅ℤ n)) x (k ℤ[ G ]· ∣ degree n 3 ∣₂)
        (sym l ∙ ℤ·≡· k (pos 3) ∙ cong (k ℤ[ ℤGroup ]·_) (sym (number n))
         ∙ sym (homPresℤ· c ∣ degree n 3 ∣₂ k)))
      ∙ homPresℤ· h ∣ degree n 3 ∣₂ k ∙ cong (k ℤ[ π'Gr n X ]·_) t ∙ rUnitℤ· (π'Gr n X) k
      where
      c : GroupHom (π'Gr n (S₊∙ (suc n))) ℤGroup
      c = GroupIso→GroupHom (πₙ'Sⁿ≅ℤ n)
      G : Cubical.Algebra.Group.Base.Group₀
      G = π'Gr n (S₊∙ (suc n))
      h : GroupHom G (π'Gr n X)
      h = π'∘∙Hom n g

    erase : (x : fst A) → isInKer mod x → isInKer i x
    erase = annihilate 12 inc killed

abstract
  compose : {X A B : Pointed₀} (n : ℕ) (k : A →∙ B) (h : X →∙ A)
    (x : π' (suc n) X) → fst (π'∘∙Hom n (k ∘∙ h)) x ≡
      fst (π'∘∙Hom n k) (fst (π'∘∙Hom n h) x)
  compose n k h = S.elim (λ _ → S.isSetPathImplicit) λ g → cong ∣_∣₂ (∘∙-assoc k h g)

module Via (base : fold north ≡ north) where
  module L = Once {A = RimSphere.Q} (fold , base)
  test = Ω→ I.read ∘∙ (L.read ∘∙ j)
  detect = test ∘∙ b
  module At (n : ℕ) where
    module R = RimReadout.Degree n
    module U = R.On base
    module K = I.In (suc (suc n))
    q = π'∘∙Hom (suc n) test
    w = π'∘∙Hom (suc n) detect

    abstract
      formula : (x : fst R.F) → fst (up³ Moore (suc n)) (fst q x) ≡
        fst K.result (fst U.read x)
      formula x = cong (fst (up³ Moore (suc n))) (compose (suc n) (Ω→ I.read) (L.read ∘∙ j) x
        ∙ cong (fst (π'∘∙Hom (suc n) (Ω→ I.read))) (compose (suc n) L.read j x))
        ∙ I.loops (suc n) _ ∙ cong (fst K.result) (L.In.formula (suc n) (fst R.q x))

      axis : (v : Axis) → fold ∘ suspFun (fst (j ∘∙ v)) ≡ idfun _ →
        (z : fst R.K) → fst q (fst (π'∘∙Hom (suc n) v) z) ≡ fst (π'∘∙Hom (suc n) letter) z
      axis v mark z = isInjective→isMono (up³ Moore (suc n)) (inject³ Moore (suc n))
        {x = fst q (fst (π'∘∙Hom (suc n) v) z)} {y = fst (π'∘∙Hom (suc n) letter) z}
        (formula (fst (π'∘∙Hom (suc n) v) z) ∙ cong (fst K.result) (U.section v mark z)
          ∙ sym (cong (fst (up³ Moore (suc n)))
            (compose (suc n) (Ω→ I.read) (toSuspPointed (S₊∙ 10)) z)
            ∙ I.loops (suc n) (fst (Unit.u (S₊∙ 10) (suc n)) z) ∙ cong (fst K.result) (Unit.formula (S₊∙ 10) (suc n) z)))

  coordinate = compGroupHom (At.U.read 8) (At.K.E 8)

  Criterion : Type₀
  Criterion = Σ[ v ∈ fst H ] ((g : GroupHom H C) →
    ((a : π' 10 (S₊∙ 7)) → isInKer g (fst r a)) →
    (u : fst H) → fst p u ≡ fst p v → isInKer g u → (x : fst H) → isInKer g x)

  module AtZeroBy (m : GroupHom A C) (kills : (x : fst A) → isInKer m x → isInKer i x) (c : Criterion) where
    γ = compGroupHom coordinate m
    private
      module L₀ = Test.Along p γ (fst c)
      after = compGroupHom (At.K.E 8) m
      abstract
        rim : (a : π' 10 (S₊∙ 7)) → isInKer γ (fst r a)
        rim a = cong (fst after) (At.U.kill 8 a) ∙ pres1 (snd after)
    abstract
      vanishes : (x : fst H) → isInKer p x → isInKer (At.q 8) x
      vanishes x t = inject³ Moore 9 (fst (At.q 8) x) (At.formula 8 x ∙ kills (fst coordinate x)
        (L₀.vanish (snd c (compGroupHom γ idGroupHom) rim) x t))

  module AtZero = AtZeroBy mod erase
