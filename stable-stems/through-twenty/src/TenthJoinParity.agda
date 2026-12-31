{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthJoinParity where

-- The corrected word detects an odd coefficient in the cyclic
-- kernel on S⁷. The fifth suspension must therefore survive on S¹⁰.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module QuaternionicJoinLive where
  -- The corrected octonion word has nonzero James invariant after
  -- postcomposition by ν₅. Indeed its ordered pairs read the self-join
  -- of the quaternionic projection, which represents ν² up to sign.

  import Cubical.HITs.PropositionalTruncation as T
  import StemSeven.JamesJoin as JJ

  private module JoinSquareInvariant where
    -- For nullity of the self-join one may use the natural suspension
    -- chart on each half. The change of chart in the middle contributes
    -- only a sign and ordinary suspension commutes with reflection.
    open import Cubical.Foundations.Function using (_∘_; idfun)
    open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; retEq; secEq)
    open import Cubical.Data.Bool using (Bool; false; true)
    open import Cubical.Data.Nat using (ℕ; suc; _+_)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Sn using (S₊; S₊∙; invSphere; invSphere²)
    open import Cubical.HITs.Susp using (north; south; merid; suspFun)
    import Cubical.HITs.Join as J
    import SyntheticGeometry.BS3.Polar.JoinMaps as JM
    open import SphereChartSign using (act; module On)

    module For (q : S₊ 7 → S₊ 4) where
      private
        e = JJ.left 7 (S₊ 7)
        t = JJ.chart 4 (S₊ 4)
        a = JJ.left 7 (S₊ 4)
        b = JJ.chart 4 (S₊ 7)
        change : S₊ 12 ≃ S₊ 12
        change = compEquiv (invEquiv a) b
        u : S₊ 12 → S₊ 9
        u = JJ.up 5 q
        v : S₊ 15 → S₊ 12
        v = JJ.up 8 q
        w = J.join→ (idfun (S₊ 7)) q

        abstract
          move : (i : Bool) (x : S₊ 12) → u (act 12 i x) ≡ act 9 i (u x)
          move false x = refl
          move true north = refl
          move true south = refl
          move true (merid x j) = refl

          compare : (z : J.join (S₊ 7) (S₊ 7)) →
            fst t (J.join→ q q z) ≡ u (fst change (v (fst e z)))
          compare z = cong (fst t) (sym (JM.map-compose (idfun _) q q (idfun _) z))
            ∙ JJ.natural 4 q (w z)
            ∙ cong (u ∘ fst b) (sym (retEq a (w z)) ∙ cong (invEq a) (JJ.natural-left 7 q z))

          back : (i : Bool) (x : S₊ 9) → act 9 i (act 9 i x) ≡ x
          back false x = refl
          back true x = invSphere² 9 x

      module At (z : J.join (S₊ 4) (S₊ 4)) (p : (x : J.join (S₊ 7) (S₊ 7)) → z ≡ J.join→ q q x) where
        private
          c = fst t z
          abstract
            formula : (i : Bool) → fst change ≡ act 12 i → (x : S₊ 15) → u (v x) ≡ act 9 i c
            formula i eq x = sym (back i (u (v x)))
              ∙ cong (act 9 i) (sym (cong (fst t) (p (invEq e x)) ∙ compare (invEq e x)
                ∙ cong (u ∘ fst change ∘ v) (secEq e x)
                ∙ cong (λ g → u (g (v x))) eq ∙ move i (v x)))

        abstract
          constant : T.∥ Σ[ c ∈ S₊ 9 ] ((x : S₊ 15) → u (v x) ≡ c) ∥₁
          constant = T.map (λ { (i , eq) → act 9 i c , formula i eq }) (On.sign 10 change)

  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; snotz)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn using (S₊; S₊∙)
  open import Cubical.HITs.Susp using (suspFun)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import CayleyDicksonPointedProjection using () renaming (projection-pointed to q)
  open import LowProducts using (ν; ν·ν)
  open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
  import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Supplements
  import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
  import StemSeven.EtaPre as Pre
  import SuspensionComposition as Susp

  open import JamesJoinReadout using (detect; module At)
  open IsGroupHom

  private
    module O = Supplements.Construction.Octonion Polar.agreement
    module C = At q O.octonion-product O.octonion-left-unit O.octonion-right-unit
    module J = JoinSquareInvariant.For (fst q)
    e = sixth-stem 1
    g = ν 4 ∘∙ ν 7

    abstract
      ordinary : (k : ℕ) → fst (ν k) ≡ fst (Susp.Along.ordinary 6 3 (suc k) q)
      ordinary zero = sym (cong fst (Pre.With.to-normal q))
      ordinary (suc k) = sym (cong fst (Pre.With.to-normal (ν k))) ∙ cong suspFun (ordinary k)

      nonzero : ¬ (∣ g ∣₂ ≡ 1π' 15)
      nonzero p = snotz (cong fst (sym (retEq (fst e) (1 , tt))
        ∙ cong (invEq (fst e)) (sixth-stem-at-one 1 ∙ sym (ν·ν 1) ∙ p ∙ sym (pres1 (snd e)))
        ∙ retEq (fst e) (0 , tt)))

      forbid : (c : S₊ 9) → ¬ ((s : S₊ 15) → JJ.up 5 (fst q) (JJ.up 8 (fst q) s) ≡ c)
      forbid c p = nonzero (cong ∣_∣₂ (constantPointed≡ g (funExt (λ x → same x ∙ sym (same (pt (S₊∙ 15))) ∙ snd g))))
        where
        same : (x : S₊ 15) → fst g x ≡ c
        same x = (λ i → ordinary 4 i (ordinary 7 i x)) ∙ p x

  witness = C.witness
  x = ∣ ν 0 ∘∙ witness ∣₂

  abstract
    live : ¬ isInKer detect x
    live d = T.rec Empty.isProp⊥ (λ p → T.rec Empty.isProp⊥
      (λ { (c , b) → forbid c b }) (J.At.constant _ p))
      (C.null (cong (fst detect) (cong ∣_∣₂ (cong (_∘∙ witness) (Pre.With.to-normal q))) ∙ d))

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'-comm; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (ν; η; η²; η·η²; module StableRight)
open import StemSeven.TorsionTransfer using (inverse)
open import TenthOddCriterion using () renaming (period to period₇)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate; module Post)
open import TenthSuspensions using (A; E₉; from-ten)
open import TenthDetection using (module Whitehead)
open import ThirteenSeven using (A₇)
open import ThirteenBinary using (νσν; δν²)
open import ThreeByThree using (Period)
open import StemThree.TwoPrimaryReadout using (multiply)
open import OctonionicSquare using (module Tenth)
open import OddTenth using (stable)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSixth using (sixth-stem)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import TenthDescent using (to-seven; onto-seven)
open import JamesOddLower using (triple-kernel)
open import ThirteenParity using (ν₁₀σ; Wη; E³)
open import JamesJoinReadout using (detect)
open QuaternionicJoinLive using (witness; x; live)
import NineSquareEta as N
import TenthCyclic as K
import NullHopf as H
import MarkedNullHopf as M
import ThirteenParity as P
import CyclicImageParity
import DeltaNuSquare
open ST using (∣_∣₂)
open IsGroupHom

private
  module X = GroupStr (snd A₇)
  module Y = GroupStr (snd (A 10))
  module S = Chart 239 (Stem.G 7 4) (seventh-stem 4)
  a = Tenth.X.bottom
  g = pos 3 ℤ[ A 7 ]· a
  w = pos 6 ℤ[ A 10 ]· H.s₁₀
  bit = Chart.period 1 (Stem.G 6 1) (sixth-stem 1)
  module Read = CyclicImageParity.Along to-seven onto-seven triple-kernel detect bit

  abstract
    E-g : fst E³ g ≡ w
    E-g = homPresℤ· E³ a (pos 3) ∙ cong (pos 3 ℤ[ A 10 ]·_)
      (cong (fst E₉) (sym N.carry) ∙ homPresℤ· E₉ H.s₉ (pos 2))
      ∙ sym (multiply (A 10) H.s₁₀ 3 2)

    period : Period 2 (A 10) w
    period = sym (multiply (A 10) H.s₁₀ 2 6) ∙ sym (homPresℤ· E₉ H.s₉ (pos 12)) ∙ M.Whitehead.first

  module Test = CyclicImageParity.Test (π'-comm 15 {A = S₊∙ 7}) E³ g
    (subst (Period 2 (A 10)) (sym E-g) period) (λ q → Whitehead.survives (sym E-g ∙ q))

  abstract
    even : (u : fst (A 7)) → isInKer E³ u → Σ[ z ∈ fst (A 7) ] pos 2 ℤ[ A 7 ]· z ≡ u
    even u p = let v : Σ[ w ∈ fst (A 7) ] isInKer stable w
                   v = u , (cong (fst from-ten) p ∙ pres1 (snd from-ten))
                   i = invEq (fst K.Seven.kernel) v in
      Test.even u (fst i) (cong fst (secEq (fst K.Seven.kernel) v)) p

    all : ν₁₀σ ≡ Y.1g → (y : fst (Stem.G 7 4)) → isInKer (π'∘∙Hom 19 (ν 5)) y
    all t y = let f = π'∘∙Hom 19 (ν 5)
                  n = pos (fst (invEq (fst (seventh-stem 4)) y)) in
      cong (fst f) (sym (S.generates y)) ∙ homPresℤ· f S.generator n
        ∙ cong (n ℤ[ A 10 ]·_) (cong (fst f) (seventh-stem-at-one 4) ∙ t) ∙ rUnitℤ· (A 10) n

abstract
  live-ten : ¬ (ν₁₀σ ≡ Y.1g)
  live-ten p = live (Read.vanishes x (even (fst to-seven x)
    (Post.natural 14 7 4 (ν 0) 5 ∣ witness ∣₂ ∙ all p (fst (iterate 14 7 5) ∣ witness ∣₂))))

  whitehead : ν₁₀σ ≡ Wη
  whitehead = select P.split
    where
    select : ((ν₁₀σ ≡ Y.1g) × (νσν ≡ X.1g)) ⊎ ((ν₁₀σ ≡ Wη) × (νσν ≡ δν²)) → ν₁₀σ ≡ Wη
    select (inl (p , _)) = Empty.rec (live-ten p)
    select (inr (p , _)) = p

  product : νσν ≡ δν²
  product = P.from-whitehead live-ten

  survives : ¬ (νσν ≡ X.1g)
  survives p = DeltaNuSquare.nonzero (sym product ∙ p)

private
  module Criterion = Test.Eight (sym (multiply (A 7) a 8 3) ∙ period₇ a)
  pre = StableRight.precompose 7 1 (σ 1) (S₊∙ 7)
  module B = GroupStr (snd (A 7))

  abstract
    alive : ¬ isInKer E³ P.νσ
    alive p = live-ten (sym (Post.natural 16 9 6 (ν 2) 3 ∣ σ 1 ∣₂) ∙ p)

    stable-zero : isInKer stable P.νσ
    stable-zero = Post.natural 16 9 6 (ν 2) 5 ∣ σ 1 ∣₂ ∙ H.other-order M.full

    two : Period 2 (A 7) N.obstruction
    two = sym (multiply (A 7) a 2 12) ∙ period₇ a

abstract
  carry : pos 4 ℤ[ A 7 ]· P.νσ ≡ N.obstruction
  carry = let v : Σ[ w ∈ fst (A 7) ] isInKer stable w
              v = P.νσ , stable-zero
              i = invEq (fst K.Seven.kernel) v in
    Criterion.value P.νσ (fst i) (cong fst (secEq (fst K.Seven.kernel) v)) alive
      ∙ sym (multiply (A 7) a 4 3)

  eight : Period 8 (A 7) P.νσ
  eight = multiply (A 7) P.νσ 2 4 ∙ cong (pos 2 ℤ[ A 7 ]·_) carry ∙ two

  twelve : pos 12 ℤ[ A 7 ]· P.νσ ≡ N.obstruction
  twelve = multiply (A 7) P.νσ 3 4 ∙ cong (pos 3 ℤ[ A 7 ]·_) carry
    ∙ sym (B.·IdR _) ∙ snd (inverse 2 3 1 1 refl) (A 7) N.obstruction two

  cube : ∣ (η 4 ∘∙ η² 4) ∘∙ σ 1 ∣₂ ≡ N.obstruction
  cube = cong (fst pre) (η·η² 2) ∙ homPresℤ· pre ∣ ν 2 ∣₂ (pos 12) ∙ twelve
