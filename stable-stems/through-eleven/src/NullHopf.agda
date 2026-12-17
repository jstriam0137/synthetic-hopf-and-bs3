{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NullHopf where

-- Distinguish the four successive values of σν. A null product in
-- the stable range has consequences for BOTH intermediate kernels.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; _→∙_)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Nat.Base using (ℕ) renaming (_·_ to _*_)
open import Cubical.Data.Fin.Base using (fzero≠fone)
import Cubical.Data.Nat
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π'; π'-comm; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import Cubical.Data.Unit using (tt)
import MuClassification as Moore
import BetaOne as Beta
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Signs using (module At)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import BS3OctonionicProjection using (projection)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import SuspensionComposition using (iterate; raise; module Post)
open import UnstableClient using (fourteen-seven)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (ν)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.Projection using (Projection; SphereFibre; G)
open import OctonionicSquare using (module Tenth; module OddImage)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import StemSeven.Cyclic120 using (module Chart)
import StemSeven.EtaPre as Pre
import StemSeven.Parity as Parity
import SmallTorsion as Period
import HopfAction as Action
open Tenth using (double; aη)
open import TenthSuspensions using (A; E₉; E₁₀; E₁₁; from-nine; module Eleven)
import NineSquareEta as N
import MuProduct as M
import TenthKernels as K
import TenthCriterion as C
import JoinInterchange as Join
open import CayleyDicksonPointedProjection using (projection-pointed)
open import StableStems.Range using (module Stem)

private
  open IsGroupHom
  module U = GroupStr (snd (A 9))
  module V = GroupStr (snd (A 10))
  module W = GroupStr (snd (A 11))
  module Y = GroupStr (snd (A 7))

s₉ = N.σν
s₁₀ = fst E₉ s₉
s₁₁ = fst E₁₀ s₁₀
s₁₂ = M.σ·ν

abstract
  at-nine : s₉ ≡ ∣ σ 0 ∘∙ ν 11 ∣₂
  at-nine = cong ∣_∣₂ (suspend-composite-at 14 17 projection (ν 10))

  at-ten : s₁₀ ≡ ∣ σ 1 ∘∙ ν 12 ∣₂
  at-ten = cong (fst E₉) at-nine ∙ cong ∣_∣₂ (suspend-composite-at 15 18 (σ 0) (ν 11))

  at-eleven : s₁₁ ≡ ∣ σ 2 ∘∙ ν 13 ∣₂
  at-eleven = cong (fst E₁₀) at-ten ∙ cong ∣_∣₂ (suspend-composite-at 16 19 (σ 1) (ν 12))

  stable : fst from-nine s₉ ≡ s₁₂
  stable = cong (fst E₁₁) at-eleven ∙ cong ∣_∣₂ (suspend-composite-at 17 20 (σ 2) (ν 13))

  nonzero : ¬ (s₉ ≡ U.1g)
  nonzero p = N.outside T.∣ Y.1g , pres1 (snd double) ∙ sym p ∣₁

  -- Both the image of double suspension and the next kernel are
  -- contained in the even coset. Thus σν survives at least one step.
  at-ten-nonzero : ¬ (s₁₀ ≡ V.1g)
  at-ten-nonzero p = N.outside (T.map (λ { (i , q) → (pos (fst i) ℤ[ A 7 ]· N.lift) ,
    homPresℤ· double N.lift (pos (fst i)) ∙ cong (pos (fst i) ℤ[ A 9 ]·_) (sym N.formula)
      ∙ q }) (transport (K.K₉.kernel s₉) p))

  twelve : pos 12 ℤ[ A 9 ]· s₉ ≡ fst double N.six
  twelve = multiply (A 9) s₉ 6 2 ∙ cong (pos 6 ℤ[ A 9 ]·_) N.carry
    ∙ sym (homPresℤ· double Tenth.X.bottom (pos 6))

  criterion : (pos 12 ℤ[ A 9 ]· s₉ ≡ U.1g) ≡ (N.six ≡ Y.1g)
  criterion = hPropExt (U.is-set _ _) (Y.is-set _ _)
    (λ p → T.rec (Y.is-set _ _) (Sum.rec (λ q → q)
      (λ q → GroupTheory.1gUniqueL (A 7) N.six
        (sym (At.double (A 7) N.six) ∙ sym (multiply (A 7) Tenth.X.bottom 2 6) ∙ sym q)))
      (transport (N.kernel N.six) (sym twelve ∙ p)))
    (λ q → twelve ∙ cong (fst double) q ∙ pres1 (snd double))

  from-extra : ¬ (aη ≡ Y.1g) → ¬ (pos 12 ℤ[ A 9 ]· s₉ ≡ U.1g)
  from-extra nz p = nz (transport N.obstruction-zero
    (multiply (A 7) Tenth.X.bottom 2 6 ∙ cong (pos 2 ℤ[ A 7 ]·_) (transport criterion p)
      ∙ rUnitℤ· (A 7) (pos 2)))

-- This argument works for any tower of three maps with binary kernels.
module Binary {G H : Group₀} (f : GroupHom G H) (u : fst G)
  (period : pos 2 ℤ[ G ]· u ≡ GroupStr.1g (snd G))
  (cases : (x : fst G) → isInKer f x → T.∥ (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ u) ∥₁) where
  private module B = GroupStr (snd G)
  abstract
    twice : (x : fst G) → isInKer f x → pos 2 ℤ[ G ]· x ≡ B.1g
    twice x p = T.rec (B.is-set _ _) (Sum.rec
      (λ q → cong (pos 2 ℤ[ G ]·_) q ∙ rUnitℤ· G (pos 2))
      (λ q → cong (pos 2 ℤ[ G ]·_) q ∙ period)) (cases x p)

    identify : (x : fst G) → isInKer f x → ¬ (x ≡ B.1g) → x ≡ u
    identify x p nz = T.rec (B.is-set _ _) (Sum.rec (λ q → Empty.rec (nz q)) (λ q → q)) (cases x p)

private
  abstract
    read : (G : Group₀) (u x : fst G) (i : Fin 2) → pos (fst i) ℤ[ G ]· u ≡ x →
      (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ u)
    read G u x = ℤ/2-elim {A = λ i → pos (fst i) ℤ[ G ]· u ≡ x →
      (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ u)}
      (λ p → inl (sym p)) (λ p → inr (sym p ∙ GroupStr.·IdR (snd G) u))

  module Nine = Binary E₉ K.K₉.u K.K₉.period (λ x p →
    T.map (λ { (i , q) → read (A 9) K.K₉.u x i q }) (transport (K.K₉.kernel x) p))
  module Ten = Binary E₁₀ K.K₁₀.u K.K₁₀.period (λ x p →
    T.map (λ { (i , q) → read (A 10) K.K₁₀.u x i q }) (transport (K.K₁₀.kernel x) p))
  module Last = Binary E₁₁ Eleven.square
    (At.double (A 11) Eleven.square ∙ Eleven.twice) (λ x p → T.∣ Eleven.kernel x p ∣₁)

-- Killing just the 2-primary part of the stable product suffices.
AtTwo = pos 3 ℤ[ A 12 ]· s₁₂ ≡ 1π' 22
Full = s₁₂ ≡ 1π' 22

abstract
  restrict : Full → AtTwo
  restrict p = cong (pos 3 ℤ[ A 12 ]·_) p ∙ rUnitℤ· (A 12) (pos 3)

module Vanishing (zero : AtTwo) where
  abstract
    last : isInKer E₁₁ (pos 3 ℤ[ A 11 ]· s₁₁)
    last = homPresℤ· E₁₁ s₁₁ (pos 3) ∙ cong (pos 3 ℤ[ A 12 ]·_) stable ∙ zero

    middle : isInKer E₁₀ (pos 6 ℤ[ A 10 ]· s₁₀)
    middle = homPresℤ· E₁₀ s₁₀ (pos 6) ∙ multiply (A 11) s₁₁ 2 3 ∙ Last.twice _ last

    first : isInKer E₉ (pos 12 ℤ[ A 9 ]· s₉)
    first = homPresℤ· E₉ s₉ (pos 12) ∙ multiply (A 10) s₁₀ 2 6 ∙ Ten.twice _ middle

  module Exact (nz : ¬ (pos 12 ℤ[ A 9 ]· s₉ ≡ U.1g)) where
    abstract
      nine : pos 12 ℤ[ A 9 ]· s₉ ≡ K.K₉.u
      nine = Nine.identify _ first nz

      nine-nonzero : ¬ (K.K₉.u ≡ U.1g)
      nine-nonzero p = nz (nine ∙ p)

      survives : ¬ (pos 6 ℤ[ A 10 ]· s₁₀ ≡ V.1g)
      survives p = nz (multiply (A 9) s₉ 2 6 ∙ Nine.twice _ (homPresℤ· E₉ s₉ (pos 6) ∙ p))

      ten : pos 6 ℤ[ A 10 ]· s₁₀ ≡ K.K₁₀.u
      ten = Ten.identify _ middle survives

      ten-nonzero : ¬ (K.K₁₀.u ≡ V.1g)
      ten-nonzero p = survives (ten ∙ p)

      eleven : pos 3 ℤ[ A 11 ]· s₁₁ ≡ Eleven.square
      eleven = Last.identify _ last (λ p → survives
        (multiply (A 10) s₁₀ 2 3 ∙ Ten.twice _ (homPresℤ· E₁₀ s₁₀ (pos 3) ∙ p)))

      upper : ImageBound 24 (fst double) → C.Upper
      upper small = K.from-nine-bound nine-nonzero ten-nonzero 6 (Tenth.from-image 24 small)

-- A map out of a cyclic group, with values killed by 2k, has values
-- killed by k if that holds on just one class which admits no half.
module OddTest {B D : Group₀} (comm : Comm B) (ab : Comm D)
  (f : GroupHom B D) (g x : fst B) (i : ℕ)
  (rep : pos i ℤ[ B ]· g ≡ x) (odd : ¬ At.Half B x) where
  private module H = GroupStr (snd D)
  abstract
    halve : (k : ℕ) → pos (2 * k) ℤ[ D ]· fst f g ≡ H.1g →
      pos k ℤ[ D ]· fst f x ≡ H.1g → pos k ℤ[ D ]· fst f g ≡ H.1g
    halve k p q = sym (OddImage.read comm g (compGroupHom f (Torsion.scale D ab k))
      (sym (multiply D (fst f g) 2 k) ∙ p) x i rep odd) ∙ q

-- For the 2-primary test we may use the Hopf map of ANY multiplication
-- with spherical fibre. No equality of the two octonion products is used.
module ProjectionTest (p : Projection) (s : SphereFibre p) where
  private
    module C₇ = Chart 239 G (seventh-stem 0)
    g = ∣ σ 0 ∣₂
    x = ∣ suspMap 14 p ∣₂
    i = fst (invEq (fst (seventh-stem 0)) x)
    pre = Pre.With.At.by (ν 10) (S₊∙ 9)
    f = compGroupHom pre from-nine
    module H = GroupStr (snd (A 12))

    abstract
      rep : pos i ℤ[ G ]· g ≡ x
      rep = cong (pos i ℤ[ G ]·_) (sym (seventh-stem-at-one 0)) ∙ C₇.generates x

      odd : ¬ At.Half G x
      odd (b , r) = fzero≠fone {k = 0}
        (sym (Parity.twice-zero b) ∙ cong (fst Parity.χ) r ∙ Parity.On.hit p s)

      base : fst f g ≡ s₁₂
      base = cong (fst from-nine) (sym at-nine) ∙ stable

  module Detect {D : Group₀} (comm : Comm D) (h : GroupHom G D) where
    private
      module Read = OddTest (π'-comm 14 {A = S₊∙ 9}) comm h g x i rep odd
      module Value = Period.Powers D (fst h x)
    abstract
      primary : pos 24 ℤ[ D ]· fst h g ≡ GroupStr.1g (snd D) →
        pos 3 ℤ[ D ]· fst h x ≡ GroupStr.1g (snd D) →
        pos 3 ℤ[ D ]· fst h g ≡ GroupStr.1g (snd D)
      primary r q = Read.halve 3 (Read.halve 6 (Read.halve 12 r
        (Value.multiple 4 3 q)) (Value.multiple 2 3 q)) q

  product : fst (A 12)
  product = fst from-nine ∣ suspMap 14 p ∘∙ ν 11 ∣₂

  Test = pos 3 ℤ[ A 12 ]· product ≡ H.1g

  abstract
    transfer : Test → AtTwo
    transfer q = cong (pos 3 ℤ[ A 12 ]·_) (sym base) ∙ Detect.primary
      (π'-comm 20 {A = S₊∙ 12}) f (cong (pos 24 ℤ[ A 12 ]·_) base ∙ M.sigma-nu-period) q

    test : Test ≡ AtTwo
    test = hPropExt (H.is-set _ _) (H.is-set _ _) transfer (λ q →
      cong (pos 3 ℤ[ A 12 ]·_) (cong (fst f) (sym rep)
        ∙ homPresℤ· f g (pos i) ∙ cong (pos i ℤ[ A 12 ]·_) base)
        ∙ sym (multiply (A 12) s₁₂ 3 i)
        ∙ cong (λ n → pos n ℤ[ A 12 ]· s₁₂) (Cubical.Data.Nat.·-comm 3 i)
        ∙ multiply (A 12) s₁₂ i 3 ∙ cong (pos i ℤ[ A 12 ]·_) q ∙ rUnitℤ· (A 12) _)

module Equivariant = ProjectionTest Action.Seven.projection T.∣ Action.Seven.fibre ∣₁

-- The opposite composite one suspension before stability is useful
-- independently. Its vanishing eliminates the entire quaternionic
-- summand on the way from S⁴ to S¹⁰.
Opposite = ∣ ν 6 ∘∙ σ 5 ∣₂ ≡ 1π' 21

OppositeAtTwo = pos 3 ℤ[ A 11 ]· ∣ ν 6 ∘∙ σ 5 ∣₂ ≡ 1π' 21

private
  scale : (n : ℕ) → GroupHom (A 11) (A 11)
  scale = Torsion.scale (A 11) (π'-comm 19 {A = S₊∙ 11})

module ReverseProduct (n : ℕ) (vanish : pos n ℤ[ A 11 ]· ∣ ν 6 ∘∙ σ 5 ∣₂ ≡ 1π' 21) where
  private
    B = π'Gr 13 (S₊∙ 7)
    D = π'Gr 19 (S₊∙ 13)
    R = π'Gr 20 (S₊∙ 14)
    H = π'Gr 13 (S₊∙ 11)
    E = suspMapπ'Hom {A = S₊∙ 13} 19
    module C₀ = Chart 119 B fourteen-seven
    module D₇ = Chart 239 D (seventh-stem 4)
    module R₇ = Chart 239 R (seventh-stem 5)
    module H₃ = Chart 23 H (third-stem 6)
    pre = compGroupHom (Pre.With.At.by (σ 4) (S₊∙ 11)) (scale n)

    scale₁₀ = Torsion.scale (A 10) (π'-comm 18 {A = S₊∙ 10}) n

    abstract
      even : (b : fst B) → At.Half D (fst (iterate 13 6 6) b)
      even b = D₇.divide 119 2 refl _ (sym (homPresℤ· u b (pos 120))
        ∙ cong (fst u) (C₀.period b) ∙ pres1 (snd u))
        where
        u : GroupHom B D
        u = iterate 13 6 6

      all-left : (a : fst H) → isInKer pre a
      all-left a = cong (fst pre) (sym (H₃.generates a))
        ∙ homPresℤ· pre H₃.generator k
        ∙ cong (k ℤ[ A 11 ]·_) (cong (fst pre) (third-stem-at-one 6) ∙ vanish)
        ∙ rUnitℤ· (A 11) k
        where
        k : Cubical.Data.Int.Base.ℤ
        k = pos (fst (invEq (fst (third-stem 6)) a))

      all-right : (f : S₊∙ 14 →∙ S₊∙ 11) (b : fst R) → isInKer (compGroupHom (π'∘∙Hom 20 f) (scale n)) b
      all-right f b = cong (fst h) (sym (R₇.generates b))
        ∙ homPresℤ· h R₇.generator k
        ∙ cong (k ℤ[ A 11 ]·_) (cong (fst h) (seventh-stem-at-one 5) ∙ all-left ∣ f ∣₂)
        ∙ rUnitℤ· (A 11) k
        where
        h : GroupHom R (A 11)
        h = compGroupHom (π'∘∙Hom 20 f) (scale n)
        k : Cubical.Data.Int.Base.ℤ
        k = pos (fst (invEq (fst (seventh-stem 5)) b))

      twice-zero : (f : S₊∙ 13 →∙ S₊∙ 10) (b : fst D) →
        isInKer (compGroupHom (π'∘∙Hom 19 f) scale₁₀) (pos 2 ℤ[ D ]· b)
      twice-zero f b = homPresℤ· (compGroupHom (π'∘∙Hom 19 f) scale₁₀) b (pos 2)
        ∙ Ten.twice _ (homPresℤ· E₁₀ (fst (π'∘∙Hom 19 f) b) (pos n)
          ∙ cong (fst (scale n)) (Post.natural 19 12 9 f 1 b)
          ∙ all-right (suspMap 12 f) (fst E b))

  abstract
    quaternionic : (q : S₊∙ 7 →∙ S₊∙ 4) (b : fst B) →
      isInKer (compGroupHom (iterate 13 3 6) scale₁₀) (fst (π'∘∙Hom 13 q) b)
    quaternionic q b = cong (fst scale₁₀) (Post.natural 13 6 3 q 6 b
      ∙ cong (fst (π'∘∙Hom 19 (raise 6 3 6 q))) (sym (snd (even b))))
      ∙ twice-zero (raise 6 3 6 q) (fst (even b))

-- The two primary tests fit together integrally by 1 = 16 − 5 · 3.
abstract
  combine : AtTwo → Beta.σ·α₁ ≡ 1π' 22 → Full
  combine p q = sym (GroupStr.·IdR (snd (A 12)) s₁₂)
    ∙ Period.Powers.difference (A 12) s₁₂ 1 15 (sym Beta.σ·α₁-class ∙ q)
        (Period.Powers.multiple (A 12) s₁₂ 5 3 p)

-- A check in the other direction. Once detection and the size bound
-- are available, multiplication by η distinguishes the involution.
-- This argument must not be used to establish its own size hypothesis.
module AfterDetection (small : C.Upper) (detect : ¬ (M.μη² ≡ 1π' 24)) (avoid : C.DetectBeta) where
  private
    module D = C.Bounded small
    module F = D.Detected (D.via-eleven detect) avoid
    h = GroupEquiv→GroupHom F.chart
    z = pos 3 ℤ[ A 12 ]· s₁₂
    abstract
      hit : M.μη² ≡ fst M.again D.μη
      hit = T.rec (GroupStr.is-set (snd M.Eleven) _ _)
        (λ c → M.μη²-computes c ∙ cong (fst M.again) (sym (D.Mark.computes c))) Moore.exists

      miss : ¬ (D.μη ≡ z)
      miss eq = detect (hit ∙ cong (fst M.again) eq ∙ homPresℤ· M.again s₁₂ (pos 3)
        ∙ cong (pos 3 ℤ[ M.Eleven ]·_) M.sigma-nu-zero ∙ rUnitℤ· M.Eleven (pos 3))

      even : fst h (0 , tt) ≡ z → AtTwo
      even eq = sym eq ∙ pres1 (snd h)

      odd : fst h (3 , tt) ≡ z → AtTwo
      odd eq = Empty.rec (miss (sym F.at-three ∙ eq))

      cases : (j : Fin 6) → fst h (pos 3 ℤ[ ℤGroup/ 6 ]· j) ≡ z → AtTwo
      cases (0 , _) = even
      cases (1 , _) = odd
      cases (2 , _) = even
      cases (3 , _) = odd
      cases (4 , _) = even
      cases (5 , _) = odd

  abstract
    primary : AtTwo
    primary = cases i (homPresℤ· h i (pos 3) ∙ cong (pos 3 ℤ[ A 12 ]·_) (secEq (fst F.chart) s₁₂))
      where
      i : Fin 6
      i = invEq (fst F.chart) s₁₂

    full : Full
    full = combine primary (fst F.products)

-- A reflection can change the sign, but cannot change a null test.
module Signed (B : Group₀) where
  private module R = GroupStr (snd B)
  private module P = GroupTheory B
  Same : fst B → fst B → Type₀
  Same x y = T.∥ (x ≡ y) ⊎ (x ≡ R.inv y) ∥₁

  abstract
    transitive : {x y z : fst B} → Same x y → Same y z → Same x z
    transitive = T.map2 λ
      { (inl p) (inl q) → inl (p ∙ q)
      ; (inl p) (inr q) → inr (p ∙ q)
      ; (inr p) (inl q) → inr (p ∙ cong R.inv q)
      ; (inr p) (inr q) → inl (p ∙ cong R.inv q ∙ P.invInv _) }

    symmetric : {x y : fst B} → Same x y → Same y x
    symmetric = T.map (Sum.rec (λ p → inl (sym p)) (λ p → inr (sym (cong R.inv p ∙ P.invInv _))))

    zero : {x y : fst B} → Same x y → y ≡ R.1g → x ≡ R.1g
    zero e q = T.rec (R.is-set _ _) (Sum.rec (λ p → p ∙ q) (λ p → p ∙ cong R.inv q ∙ P.inv1g)) e

    map : {D : Group₀} (f : GroupHom D B) {x y : fst D} →
      T.∥ (x ≡ y) ⊎ (x ≡ GroupStr.inv (snd D) y) ∥₁ → Same (fst f x) (fst f y)
    map f = T.map (Sum.rec (λ p → inl (cong (fst f) p))
      (λ p → inr (cong (fst f) p ∙ presinv (snd f) _)))

    triple : (x : fst B) → Same (pos 2 ℤ[ B ]· x) x → pos 3 ℤ[ B ]· x ≡ R.1g
    triple x = T.rec (R.is-set _ _) (Sum.rec
      (λ p → cong (pos 3 ℤ[ B ]·_) (P.1gUniqueL x (sym (At.double B x) ∙ p)) ∙ rUnitℤ· B (pos 3))
      (λ p → cong (x R.·_) p ∙ R.·InvR x))

private
  module Stable = Signed (A 12)
  E = GroupEquiv→GroupHom (Stem.step 10 0)

  abstract
    align₃ : ν 3 ≡ raise 6 3 4 projection-pointed
    align₃ = refl
    align₇ : ν 7 ≡ raise 6 3 8 projection-pointed
    align₇ = cong (raise 10 7 4) align₃
    align₈ : ν 8 ≡ raise 6 3 9 projection-pointed
    align₈ = cong (suspMap 14) align₇
    align₁₁ : ν 11 ≡ raise 6 3 12 projection-pointed
    align₁₁ = cong (raise 14 11 4) align₇
    align₁₅ : ν 15 ≡ raise 6 3 16 projection-pointed
    align₁₅ = cong (raise 18 15 4) align₁₁
    align-σ : σ 6 ≡ raise 14 7 7 projection
    align-σ = cong (raise 17 10 4) (refl {x = σ 2})

  abstract
    reflect : (x y : fst (A 12)) → fst E x ≡ fst E y → x ≡ y
    reflect x y p = let e = fst (Stem.step 10 0) in sym (retEq e x) ∙ cong (invEq e) p ∙ retEq e y

-- Compare at S¹³ using the two join coordinates, then reflect to S¹².
module Orders (p : Projection) where
  private module J = Join.Mixed projection-pointed p
  left = fst from-nine ∣ suspMap 14 p ∘∙ ν 11 ∣₂
  right = ∣ ν 7 ∘∙ raise 14 7 7 p ∣₂

  private
    abstract
      align : fst E left ≡ J.x
      align = cong (fst E) (cong (fst E₁₁) (cong (fst E₁₀)
        (cong ∣_∣₂ (suspend-composite-at 15 18 (suspMap 14 p) (ν 11)))
        ∙ cong ∣_∣₂ (suspend-composite-at 16 19 (raise 14 7 2 p) (ν 12)))
        ∙ cong ∣_∣₂ (suspend-composite-at 17 20 (raise 14 7 3 p) (ν 13)))
        ∙ cong ∣_∣₂ (suspend-composite-at 18 21 (raise 14 7 4 p) (ν 14))
        ∙ cong ∣_∣₂ (cong (raise 14 7 5 p ∘∙_) align₁₅)

      align' : fst E right ≡ J.y
      align' = cong ∣_∣₂ (suspend-composite-at 14 21 (ν 7) (raise 14 7 7 p))
        ∙ cong ∣_∣₂ (cong (_∘∙ raise 14 7 8 p) align₈)

  abstract
    interchange : Stable.Same left right
    interchange = T.map (Sum.rec
      (λ e → inl (reflect _ _ (align ∙ e ∙ sym align')))
      (λ e → inr (reflect _ _ (align ∙ e ∙ cong (GroupStr.inv (snd (A 13))) (sym align')
        ∙ sym (presinv (snd E) right))))) J.interchange

    -- The diagonal action has two copies of the rotation. It suffices
    -- to identify that doubling up to either orientation.
    from-doubling : Stable.Same (pos 2 ℤ[ A 12 ]· left) right →
      pos 3 ℤ[ A 12 ]· left ≡ 1π' 22
    from-doubling d = Stable.triple left (Stable.transitive d (Stable.symmetric interchange))

module Rotation = Orders Action.Seven.projection
Doubling = Stable.Same (pos 2 ℤ[ A 12 ]· Rotation.left) Rotation.right

abstract
  from-rotation : Doubling → AtTwo
  from-rotation d = Equivariant.transfer (Rotation.from-doubling d)

  interchange : Stable.Same s₁₂ ∣ ν 7 ∘∙ σ 6 ∣₂
  interchange = subst2 Stable.Same (cong (fst from-nine) (sym at-nine) ∙ stable)
    (cong ∣_∣₂ (cong (ν 7 ∘∙_) (sym align-σ))) (Orders.interchange projection)

  from-opposite : Opposite → Full
  from-opposite p = Stable.zero interchange (sym (cong ∣_∣₂ (suspend-composite-at 13 20 (ν 6) (σ 5)))
    ∙ cong (fst E₁₁) p ∙ pres1 (snd E₁₁))

  other-order : Full → ∣ ν 7 ∘∙ σ 6 ∣₂ ≡ 1π' 22
  other-order = Stable.zero (Stable.symmetric interchange)

private
  module Prior = Signed (A 11)
  three = Torsion.scale (A 12) (π'-comm 20 {A = S₊∙ 12}) 3

abstract
  opposite-primary : OppositeAtTwo → AtTwo
  opposite-primary q = Stable.zero (Stable.map three interchange)
    (cong (fst three) (sym (cong ∣_∣₂ (suspend-composite-at 13 20 (ν 6) (σ 5))))
      ∙ sym (homPresℤ· E₁₁ ∣ ν 6 ∘∙ σ 5 ∣₂ (pos 3)) ∙ cong (fst E₁₁) q ∙ pres1 (snd E₁₁))

-- Doubling one step earlier controls the unstable product as well.
-- Any spherical Hopf map works on the right, since its suspension
-- has odd coordinate and the quaternionic factor has period 24.
module Earlier (p : Projection) (sphere : SphereFibre p) where
  module P = ProjectionTest p sphere
  module O = Orders p

  left = fst E₁₀ (fst E₉ ∣ suspMap 14 p ∘∙ ν 11 ∣₂)
  right = ∣ ν 6 ∘∙ raise 14 7 6 p ∣₂
  Double = Prior.Same (pos 2 ℤ[ A 11 ]· left) right

  private
    h : GroupHom G (A 11)
    h = compGroupHom (iterate 15 8 5) (π'∘∙Hom 20 (ν 6))
    module Detect = P.Detect (π'-comm 19 {A = S₊∙ 11}) h
    module C₃ = Chart 23 (π'Gr 13 (S₊∙ 11)) (third-stem 6)
    pre = Pre.With.At.by (σ 4) (S₊∙ 11)
    abstract
      period : pos 24 ℤ[ A 11 ]· ∣ ν 6 ∘∙ σ 5 ∣₂ ≡ 1π' 21
      period = sym (homPresℤ· pre ∣ ν 6 ∣₂ (pos 24))
        ∙ cong (fst pre) (C₃.period ∣ ν 6 ∣₂) ∙ pres1 (snd pre)

      reaches : Double → Stable.Same (pos 2 ℤ[ A 12 ]· O.left) O.right
      reaches d = subst2 Stable.Same (homPresℤ· E₁₁ left (pos 2))
        (cong ∣_∣₂ (suspend-composite-at 13 20 (ν 6) (raise 14 7 6 p))) (Stable.map E₁₁ d)

      six : Double → pos 3 ℤ[ A 11 ]· (pos 2 ℤ[ A 11 ]· left) ≡ 1π' 21
      six d = sym (multiply (A 11) left 3 2) ∙ multiply (A 11) left 2 3
        ∙ Last.twice _ (homPresℤ· E₁₁ left (pos 3) ∙ O.from-doubling (reaches d))

  abstract
    opposite : Double → OppositeAtTwo
    opposite d = Detect.primary period (Prior.zero (Prior.map (scale 3) (Prior.symmetric d)) (six d))

module EarlierRotation = Earlier Action.Seven.projection T.∣ Action.Seven.fibre ∣₁
