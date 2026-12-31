{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenTenthWhitehead where

-- An explicit class of order three in π₂₈(S¹⁰).
-- Its Whitehead formula fixes a generator independently of the
-- auxiliary choices in the reduced-power calculation.

open import Cubical.Foundations.Prelude

private module BinaryEtaInput where
  -- Instantiate the two-cell comparison using the existing choices
  -- of the first and second stable generators.
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Unit using (tt)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import StableStems.ClassicalLow using (first; first-at-one; module H)
  open import SuspendedEtaChain using (η₃)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import StableSecond using (second-stem; second-stem-at-one; eta-square-map)
  open import BinaryEtaCell using (M; module Build)
  open import IntegralEightCell using (F)

  private
    α = H.suspend η₃
    abstract
      one : eta-square-map 1 ≡ α 2 ∘∙ α 3
      one = suspend-composite-at 4 5 (α 1) (α 2)
      two : eta-square-map 2 ≡ α 3 ∘∙ α 4
      two = cong (suspMap 6) one ∙ suspend-composite-at 5 6 (α 2) (α 3)
      three : eta-square-map 3 ≡ α 4 ∘∙ α 5
      three = cong (suspMap 7) two ∙ suspend-composite-at 6 7 (α 3) (α 4)
      four : eta-square-map 4 ≡ α 5 ∘∙ α 6
      four = cong (suspMap 8) three ∙ suspend-composite-at 7 8 (α 4) (α 5)
      square : fst (fst (second-stem 4)) (1 , tt) ≡ ∣ α 5 ∘∙ α 6 ∣₂
      square = second-stem-at-one 4 ∙ cong ∣_∣₂ four

  abstract
    comparison : T.∥ Σ[ h ∈ (M →∙ F) ] isConnectedFun 11 (fst h) ∥₁
    comparison = Build.comparison (first 5) (α 5) (α 6) (first-at-one 5) (second-stem 4 , square)

private module TernaryHopfMark where
  -- Indivisibility of the iterated Whitehead product at S¹⁰,
  -- using the degree-ten ternary Adem relation.

  open import Cubical.Foundations.Pointed

  private module TernaryHopfColumn where
    -- Slanting the degree-30 reduction by the degree-ten sphere class
    -- gives a reduction in degree twenty. Twice the external product
    -- of the two spherical classes survives this same reduction.

    open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
    open import Cubical.Data.Empty using (⊥)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
    open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
    open import StemSeven.CubeKernel using (Exact)
    open import TernaryCoefficientTower using (Coeff; module Coeff; module Lower; iterate)
    open import TernaryCartan using (module C)
    open import TernaryWhiteheadAxes using (A; L; u)
    open import TernarySecondary using (m)
    open import RaiseFirstPower using (Loops)
    open import HighFirstPower using (Z)
    open import HigherTernaryKernel using (module Step; exact)
    open import HigherTernarySlant using (module Double)
    import SphericalSlant

    private
      opaque
        unfolding iterate
        descend : (k : ℕ) {Y : Pointed₀} (a : Coeff (k + 19) Y) →
          Exact (suc (k + 19)) Y (Coeff.op a) →
          Exact 20 (Loops k Y) (Coeff.op (iterate 19 k a))
        descend zero a p = p
        descend (suc k) a p = descend k (Lower.next a) (Step.descend a p)

    Y = Loops 10 Z
    red : coHomK-ptd 20 →∙ Y
    red = Coeff.op (iterate 19 10 C.next)

    abstract
      slant : (v : L) → ((x : A) → m (u x) v ≡ refl) → fst red v ≡ pt Y
      slant v = SphericalSlant.On.slant 19 9 C.next v

      nonzero : ((x y : A) → fst red (u x ⌣ₖ (u y +ₖ u y)) ≡ pt Y) → ⊥
      nonzero = Double.nonzero 9 9 (iterate 19 10 C.next) (descend 10 C.next exact)

  private module TernaryHopfObstruction where
    -- A genuine obstruction to extending the identity and the
    -- Whitehead square over S¹⁰ × S¹⁹. Restricting the difference
    -- of the two nullhomotopies to the vertical axis recovers the
    -- modulo-three Hopf class of the Whitehead square.

    open import Cubical.ZCohomology.Base

    private module TernaryHopfLive where
      -- The mod-three square detects the Whitehead square of S¹⁰.
      -- A nullhomotopy in its fibre would give an extension over
      -- S¹⁰ × S¹⁰ with zero square, contradicting the mixed term.

      private module TernaryHopfDifference where
        -- A loop in the space of integral degree-twenty classes represents
        -- the change of the square nullhomotopy. The suspended family and
        -- slant recover the change modulo three, up to a constant loop.

        open import Cubical.Foundations.Path using (Square→compPath; compPathr-cancel; compPathl-cancel; compPath→Square)
        open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc; cong-∙)
        open import Cubical.Data.Sigma using (ΣPathP)
        open import Cubical.HITs.Susp using (Susp; north; south; merid)
        open import Cubical.ZCohomology.GroupStructure using (0ₖ)
        open import TernaryWhiteheadAxes using (A; B; a; K; L; u)
        open import TernarySecondary using (m; SquareZero)
        open import TernarySquareDifference using (sq; pull-square)

        module At (Y : Pointed₀) (red : coHomK-ptd 20 →∙ Y) where
          ρ = fst red
          Z = Σ[ v ∈ K ] ρ (sq v) ≡ pt Y
          lift-square : (v : K) → SquareZero v → Z
          lift-square v s = v , cong ρ s ∙ snd red

          Slant = (v : L) → ((x : A) → m (u x) v ≡ refl) → ρ v ≡ pt Y

          private
            abstract
              common : (v : Susp B → L) → ((y : Susp B) → ρ (v y) ≡ pt Y) →
                Σ[ c ∈ ρ (v north) ≡ ρ (v south) ] ((y : B) → cong ρ (cong v (merid y)) ≡ c)
              common v p = (p north ∙ refl) ∙ sym (p south) , λ y →
                sym (compPathr-cancel (sym (p south)) _) ∙ cong (_∙ sym (p south))
                  (Square→compPath {p = cong ρ (cong v (merid y))} {q = refl}
                    {r = p north} {s = p south} (λ i → p (merid y i)))

              column : Slant → (h : B → 0ₖ 20 ≡ 0ₖ 20) →
                ((x : A) (y : B) → cong (m (u x)) (h y) ≡ refl) →
                Σ[ c ∈ ρ (0ₖ 20) ≡ ρ (0ₖ 20) ] ((y : B) → cong ρ (h y) ≡ c)
              column sl h z = common v (λ t → sl (v t) (λ x → p x t))
                where
                v : Susp B → L
                v north = 0ₖ 20
                v south = 0ₖ 20
                v (merid y i) = h y i
                p : (x : A) (t : Susp B) → m (u x) (v t) ≡ refl
                p x north = TernarySecondary.base (u x)
                p x south = TernarySecondary.base (u x)
                p x (merid y i) = compPath→Square {p = cong (m (u x)) (h y)} {q = refl}
                  {r = TernarySecondary.base (u x)} {s = TernarySecondary.base (u x)}
                  (cong (_∙ TernarySecondary.base (u x)) (z x y)
                    ∙ sym (Cubical.Foundations.GroupoidLaws.lUnit _) ∙ rUnit _) i

              compare : {v w : K} (p : v ≡ w) (s : SquareZero v) (t : SquareZero w)
                (c : ρ (0ₖ 20) ≡ ρ (0ₖ 20)) → cong ρ (sym s ∙ pull-square p t) ≡ c →
                Path Z (v , cong ρ s ∙ c ∙ snd red) (lift-square w t)
              compare p s t c e = ΣPathP (p , compPath→Square
                {p = cong ρ (cong sq p)} {q = refl} {r = cong ρ s ∙ c ∙ snd red}
                {s = cong ρ t ∙ snd red}
                (assoc _ _ _ ∙ cong (_∙ snd red) (sym (cong-∙ ρ (cong sq p) t)
                  ∙ sym (compPathl-cancel (cong ρ s) (cong ρ (pull-square p t)))
                  ∙ cong (cong ρ s ∙_) (sym (cong-∙ ρ (sym s) (pull-square p t)) ∙ e))
                  ∙ sym (assoc _ _ _) ∙ rUnit _))

          abstract
            lift-null : Slant → (f : B → K) (p : (y : B) → u a ≡ f y)
              (s : SquareZero (u a)) (t : (y : B) → SquareZero (f y)) →
              ((x : A) (y : B) → cong (m (u x)) (sym s ∙ pull-square (p y) (t y)) ≡ refl) →
              Σ[ w ∈ Z ] ((y : B) → lift-square (f y) (t y) ≡ w)
            lift-null sl f p s t z = let c , h = column sl (λ y → sym s ∙ pull-square (p y) (t y)) z in
              (u a , cong ρ s ∙ c ∙ snd red) , λ y → sym (compare (p y) s (t y) c (h y))

      open import Cubical.Data.Empty using (⊥; isProp⊥)
      open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
      open import Cubical.Data.Unit using (tt)
      open import Cubical.Data.Sum.Base using (inl)
      open import Cubical.HITs.Sn using (S₊∙)
      import Cubical.HITs.PropositionalTruncation as T
      open import Cubical.ZCohomology.GroupStructure using (_+ₖ_; lUnitₖ; rUnitₖ)
      open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
      open import Cubical.ZCohomology.RingStructure.GradedCommutativity
      open import Cubical.ZCohomology.RingStructure.RingLaws using (leftDistr-⌣ₖ; rightDistr-⌣ₖ)
      open import TernaryWhiteheadAxes using (A; B; K; u; sum)
      open import TernarySecondary using (SquareZero)
      open import TernarySquareDifference using (sq)

      import WhiteheadProductCell

      private
        ι = idfun∙ (S₊∙ 10)
        module P = WhiteheadProductCell.At 8 8 ι ι

        abstract
          commute : (v w : K) → v ⌣ₖ w ≡ w ⌣ₖ v
          commute v w = gradedComm'-⌣ₖ 10 10 v w ∙ -ₖ'-gen-inl-left 10 10 tt (inl tt) _
            ∙ cong (λ p → subst coHomK p (w ⌣ₖ v)) (isSetℕ _ _ (PlusBis.+'-comm 10 10) refl)
            ∙ transportRefl _

          expand : (v w : K) → SquareZero v → SquareZero w →
            sq (v +ₖ w) ≡ v ⌣ₖ (w +ₖ w)
          expand v w p q = rightDistr-⌣ₖ 10 10 v w (v +ₖ w)
            ∙ cong₂ _+ₖ_ (leftDistr-⌣ₖ 10 10 v v w
                ∙ cong (_+ₖ v ⌣ₖ w) p ∙ lUnitₖ 20 _)
              (leftDistr-⌣ₖ 10 10 w v w
                ∙ cong (w ⌣ₖ v +ₖ_) q ∙ rUnitₖ 20 _ ∙ commute w v)
            ∙ sym (leftDistr-⌣ₖ 10 10 v w w)

      module At (Y : Pointed₀) (red : coHomK-ptd 20 →∙ Y) where
        module D = TernaryHopfDifference.At Y red
        Column = ((x y : A) → fst red (u x ⌣ₖ (u y +ₖ u y)) ≡ pt Y) → ⊥

        module Given (nz : Column) (s : (x : A) → SquareZero (u x)) where
          lift₁ : A → D.Z
          lift₁ x = D.lift-square (u x) (s x)
          module L = P.After lift₁

          private
            abstract
              impossible : L.Extension → ⊥
              impossible (f , l , r) = T.rec isProp⊥ (λ h → nz λ x y → cong (fst red)
                (sym (cong sq (h x y) ∙ expand (u x) (u y) (s x) (s y))) ∙ snd (f x y))
                (sum (λ x y → fst (f x y)) (λ x → cong fst (l x)) (λ y → cong fst (r y)))

          abstract
            nonzero : (w : D.Z) → ((y : B) → lift₁ (P.w y) ≡ w) → ⊥
            nonzero w p = impossible (L.extend w p)

    open import Cubical.Data.Empty using (⊥; isProp⊥)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Whitehead using ([_∣_])
    open import Cubical.ZCohomology.GroupStructure using (0ₖ)
    open import TernaryWhiteheadAxes using (A; B; a; u; linear; vertical)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import TernaryCartan using (module D)
    open import TernaryWhiteheadFactor using (G; value)
    open import HighFirstPower using (Z)
    open import TernarySecondary using (Data; level; m; operation; Signs; SquareZero; Choice)
    open import TernarySquareDifference using (pull; pull-square; module On)

    import TernaryWhiteheadFactor

    module At (Y : Pointed₀) (red : coHomK-ptd 20 →∙ Y) where
      module H = TernaryHopfLive.At Y red
      module R = H.D

      module Given (nz : H.Column) (sl : R.Slant) (n : Choice)
        (s : (x : A) → SquareZero (u x)) (l : (x : A) → Signs (u x))
        (z : (x : A) → operation n (u x , l x , s x) ≡ refl) where
        module V = H.Given nz s

        private
          Fib = Σ[ d ∈ Data ] operation n d ≡ refl
          j : A → Fib
          j x = (u x , l x , s x) , z x
          module Factor = TernaryWhiteheadFactor.At Z D.exponent Data level (operation n) j

          forget : Fib → R.Z
          forget ((v , _ , p) , _) = R.lift-square v p

          module Along (f : A → B → Fib) where
            v : A → B → TernaryWhiteheadAxes.K
            v x y = fst (fst (f x y))
            d : (x : A) (y : B) → Signs (v x y)
            d x y = fst (snd (fst (f x y)))
            t : (x : A) (y : B) → SquareZero (v x y)
            t x y = snd (snd (fst (f x y)))

            module With (p : (x : A) (y : B) → u x ≡ v x y) where
              h : A → B → 0ₖ 20 ≡ 0ₖ 20
              h x y = sym (s x) ∙ pull-square (p x y) (t x y)

              abstract
                vanish : T.∥ ((x : A) (y : B) → cong (m (u x)) (h a y) ≡ refl) ∥₁
                vanish = T.map2 (λ k r x y → cong (cong (m (u x))) (sym (k x y)) ∙ r x y)
                  (vertical h)
                  (On.difference n (λ x _ → l x) (λ x y → pull (p x y) (d x y))
                    (λ x _ → s x) (λ x y → pull-square (p x y) (t x y))
                    (λ x _ → z x) (λ x y → On.transport-test n (u x) (v x y) (p x y)
                      (d x y) (t x y) (snd (f x y))))

                exclude : ((y : B) → f a y ≡ j (fst [ idfun∙ (S₊∙ 10) ∣ idfun∙ (S₊∙ 10) ] y)) → ⊥
                exclude r = T.rec isProp⊥ (λ k → let w , e = R.lift-null sl (v a) (p a) (s a) (t a) k in
                  V.nonzero w (λ y → cong forget (sym (r y)) ∙ e y)) vanish

          abstract
            impossible : Factor.W.Extension → ⊥
            impossible (f , p , q) = T.rec isProp⊥ (λ r → Along.With.exclude f r q)
              (linear (Along.v f) (λ x → cong (λ z → fst (fst z)) (p x)))

        abstract
          indivisible : (w : fst G) → pos 3 ℤ[ G ]· w ≡ value → ⊥
          indivisible w p = T.rec isProp⊥ impossible (Factor.extend w p)

  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Empty using (⊥; isProp⊥)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.ZCohomology.GroupStructure using (-ₖ_)
  open import Cubical.ZCohomology.Properties using (isConnectedKn)
  open import TernaryLongTest using (Comparison)
  open import TernarySecondary using (operation; Signs; SquareZero; Fourth; Choice; exists)
  open import TernaryWhiteheadAxes using (A; K; u)
  open import TernaryWhiteheadFactor using (G; value)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
  import ReducedFourthPower as P
  module C = TernaryHopfColumn
  module O = TernaryHopfObstruction
  import SyntheticGeometry.Cellular.HomotopyDimension as Dim
  open import HighFirstPower using (Z; module X)

  private
    module Test = O.At C.Y C.red

    abstract
      squares : T.∥ ((x : A) → SquareZero (u x)) ∥₁
      squares = Dim.sphere 10 (λ x → SquareZero (u x)) λ _ →
        isConnectedSubtr 11 9 (isConnectedPath 20 (isConnectedKn 19) _ _)

      fourth : (f : A → K) → T.∥ ((x : A) → Fourth (f x)) ∥₁
      fourth f = Dim.sphere 10 (λ x → Fourth (f x)) λ _ →
        isConnectedSubtr 11 15 (isConnectedPath 26 (isConnectedPath 27 P.R.connected _ _) _ _)

      signs : T.∥ ((x : A) → Signs (u x)) ∥₁
      signs = T.map2 (λ p q x → p x , q x) (fourth u) (fourth (λ x → -ₖ u x))

      fixed : (f : A → typ (Ω Z)) → T.∥ ((x : A) → f x ≡ refl) ∥₁
      fixed f = Dim.sphere 10 (λ x → f x ≡ refl) λ x → isConnectedSubtr 11 18
        (isConnectedPath 29 (isConnectedPath 30 (isConnectedPath 31
          (isConnectedPath 32 X.A.connected _ _) _ _) _ _) (f x) refl)

      obstruction : Choice → (w : fst G) → pos 3 ℤ[ G ]· w ≡ value → ⊥
      obstruction n w e = T.rec isProp⊥ (λ s → T.rec isProp⊥ (λ p → T.rec isProp⊥
        (λ q → Test.Given.indivisible C.nonzero C.slant n s p q w e)
        (fixed (λ x → operation n (u x , p x , s x)))) signs) squares

  abstract
    indivisible : Comparison → (w : fst G) → pos 3 ℤ[ G ]· w ≡ value → ⊥
    indivisible e w p = T.rec isProp⊥ (λ n → obstruction n w p) (exists e)

    nonzero : Comparison → ¬ (value ≡ 1π' 28)
    nonzero e p = indivisible e (1π' 28) (rUnitℤ· G (pos 3) ∙ sym p)

open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (1π'; π'-comm)
open BinaryEtaInput using (comparison)
open import TenWhiteheadTriple public using (ι; square; triple; G; E; value; period; killed; module On)

import ScalarDivision

module D = ScalarDivision.At G (π'-comm 26 {A = S₊∙ 10}) 3

abstract
  indivisible : (w : fst G) → pos 3 ℤ[ G ]· w ≡ value → ⊥
  indivisible = TernaryHopfMark.indivisible comparison

  not-divisible : ¬ D.Has value
  not-divisible = T.rec isProp⊥ λ { (w , p) → indivisible w p }

  nonzero : ¬ (value ≡ 1π' 28)
  nonzero = TernaryHopfMark.nonzero comparison
