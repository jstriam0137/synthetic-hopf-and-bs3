{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SeventhStem where

private
  module RealizeOrders where
    -- The four orders realized by odd multiples of a generator. The
    -- variation is within the class of Hopf constructions on S⁷.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat.Base using (ℕ; suc; _·_; _+_)
    open import Cubical.Data.Nat.Properties using (·-assoc; ·-comm; inj-sm·)
    open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; ≡remainder+quotient; zero-charac-gen)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Fin.Base using (fone)
    open import Cubical.Data.Sigma.Base using (_×_)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemSeven.Client using (K; Projection; SphereFibre; AtOne; necessary)
    open import StemSeven.RealizeParity using (Realized; OddParity; scale; module On)
    open import StemSeven.RealizeOdd using (odd)
    import StemSeven.Parity as P
    import StemSeven.Divisibility as D

    private module V = GroupStr (snd K)

    Order : ℕ → fst K → Type₀
    Order n x = (pos n ℤ[ K ]· x ≡ V.1g) × D.On.Detects K x n

    Example : ℕ → fst K → Type₀
    Example n x = Realized x × Order n x

    private
      abstract
        cancel : (a k n : ℕ) → let b = suc k in (n · suc a) mod (suc a · b) ≡ 0 → n mod b ≡ 0
        cancel a j n p = cong (_mod b) (inj-sm· {m = a} {l = n} {n = b · k}
            (·-comm (suc a) n ∙ sym (≡remainder+quotient (suc a · b) (n · suc a))
              ∙ cong (_+ ((suc a · b) · k)) p ∙ sym (·-assoc (suc a) b k)) ∙ ·-comm b k)
          ∙ zero-charac-gen b k
          where
          b : ℕ
          b = suc j
          k : ℕ
          k = quotient (n · suc a) / (suc a · b)

        factor : (a k : ℕ) (x : fst K) → let b = suc k in Order (suc a · b) x →
          Order b (pos (suc a) ℤ[ K ]· x)
        factor a j x (kill , det) = let b = suc j in
          (sym (multiply K x b (suc a)) ∙ cong (λ i → pos i ℤ[ K ]· x) (·-comm b (suc a)) ∙ kill) ,
          (λ n p → cancel a j n (det _ (multiply K x n (suc a) ∙ p)))

    abstract
      short : (x : fst K) → Order 16 x → ¬ AtOne K x
      short x p w = fst (necessary K x w)
        (multiply K x 5 16 ∙ cong (pos 5 ℤ[ K ]·_) (fst p) ∙ rUnitℤ· K (pos 5))

    module For (h : Projection) (s : SphereFibre h) (v : fst K)
      (a : AtOne K v) (ord : Order 240 v) where

      private
        abstract
          make : (j k : ℕ) → let d = suc k in suc j · d ≡ 240 → pos (suc j) ℤ[ P.M ]· fone ≡ fone →
            Example d (pos (suc j) ℤ[ K ]· v)
          make j k q u = On.represent h s _ (scale v (odd h s v a) (suc j) u) ,
            factor j k v (subst (λ k → Order k v) (sym q) ord)

      abstract
        full : Example 240 v
        full = On.generators h s v a , ord

        eighty : Example 80 (pos 3 ℤ[ K ]· v)
        eighty = make 2 79 refl refl

        forty-eight : Example 48 (pos 5 ℤ[ K ]· v)
        forty-eight = make 4 47 refl refl

        sixteen : Example 16 (pos 15 ℤ[ K ]· v)
        sixteen = make 14 15 refl refl

private
  module OddProjections where
    -- Concrete pointed maps. Each step adds f plus the reflection of
    -- f in both spheres. Their Hopf invariants cancel, but their
    -- stabilizations coincide, so this adds two copies of the stable class.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
    open import Cubical.Data.Int using (pos; abs)
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    open import Cubical.Homotopy.Group.Base using (∙Π)
    open import Cubical.Algebra.Group.Morphisms using (module IsGroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.Projection using (G; Projection; SphereFibre; module W)
    open import StemSeven.Reduction using (H; module ZZ; module GG)
    open import StemSeven.Stable using (K; bridge; stabilize; comparison-path)
    open import StemSeven.HistRunFlip using (flip; module On)
    open import StemSeven.HistRunResult using (sufficient)
    open import StemSeven.HopfUnit using (invariant-unit)
    open IsGroupHom

    count : ℕ → ℕ
    count zero = 1
    count (suc n) = suc (suc (count n))

    repeat : Projection → ℕ → Projection
    repeat f zero = f
    repeat f (suc n) = ∙Π {n = 15} f (∙Π {n = 15} (flip f) (repeat f n))

    module For (f : Projection) where
      private
        x = fst W.E ∣ f ∣₂
        u = fst H ∣ f ∣₂

      abstract
        invariant : (n : ℕ) → fst H ∣ repeat f n ∣₂ ≡ u
        invariant zero = refl
        invariant (suc n) = pres· (snd H) ∣ f ∣₂ ∣ ∙Π {n = 15} (flip f) (repeat f n) ∣₂
          ∙ cong (u ZZ.·_) (pres· (snd H) ∣ flip f ∣₂ ∣ repeat f n ∣₂
            ∙ cong₂ ZZ._·_ (On.sign f) (invariant n) ∙ ZZ.·InvL u) ∙ ZZ.·IdR u

        suspended : (n : ℕ) → fst W.E ∣ repeat f n ∣₂ ≡ pos (count n) ℤ[ G ]· x
        suspended zero = sym (GG.·IdR x)
        suspended (suc n) = pres· (snd W.E) ∣ f ∣₂ ∣ ∙Π {n = 15} (flip f) (repeat f n) ∣₂
          ∙ cong (x GG.·_) (pres· (snd W.E) ∣ flip f ∣₂ ∣ repeat f n ∣₂
            ∙ cong₂ GG._·_ (On.stable f) (suspended n))

        value : (n : ℕ) → stabilize (repeat f n) ≡ pos (count n) ℤ[ K ]· stabilize f
        value n = sym (comparison-path (repeat f n))
          ∙ cong (fst (fst bridge)) (suspended n)
          ∙ homPresℤ· (GroupEquiv→GroupHom bridge) x (pos (count n))
          ∙ cong (pos (count n) ℤ[ K ]·_) (comparison-path f)

        fibre : SphereFibre f → (n : ℕ) → SphereFibre (repeat f n)
        fibre s n = sufficient f s (repeat f n) (cong abs (invariant n) ∙ invariant-unit f s)

private
  module CorrectProjection where
    -- The unique unstable correction for a prescribed odd stable class.
    -- It is an element of π₁₄(S⁷). For every representing pointed map
    -- one obtains a projection by adding its suspension to the input.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Foundations.Pointed using (_→∙_)
    open import Cubical.Data.Int using (abs)
    open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
    open import Cubical.HITs.Sn using (S₊∙)
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (∙Π)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Algebra.Group.Exact using (ker∈im)
    open import Cubical.Algebra.Group.Morphisms using (module IsGroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
    open import StemSeven.Client using (G; D₇; K; Projection; SphereFibre; χ; double; bridge;
      stabilize; comparison-path; AtOne)
    open import StemSeven.Projection using (module W)
    open import StemSeven.RealizeClass using (OddParity; image)
    open import StemSeven.Reduction using (H; module ZZ; module GG)
    open import StemSeven.HistRunResult using (sufficient)
    open import StemSeven.HopfUnit using (invariant-unit)
    open import StemSeven.SuspensionZero using (first-invariant)
    import StemSeven.Parity as P
    import StemSeven.RealizeOdd as O
    open IsGroupHom

    Map = S₊∙ 14 →∙ S₊∙ 7
    correct : Projection → Map → Projection
    correct h α = ∙Π {n = 15} h (suspMap 13 α)

    module For (h : Projection) (s : SphereFibre h) where
      private
        x = image h
      abstract
        preserves : (α : Map) → fst H ∣ correct h α ∣₂ ≡ fst H ∣ h ∣₂
        preserves α = pres· (snd H) ∣ h ∣₂ ∣ suspMap 13 α ∣₂
          ∙ cong (fst H ∣ h ∣₂ ZZ.·_) (first-invariant ∣ α ∣₂) ∙ ZZ.·IdR _

        spherical : (α : Map) → SphereFibre (correct h α)
        spherical α = sufficient h s (correct h α) (cong abs (preserves α) ∙ invariant-unit h s)

      module Target (v : fst K) where
        private
          y = invEq (fst bridge) v
          diff = GG.inv x GG.· y

        Correction = Σ[ d ∈ fst D₇ ] fst double d ≡ diff

        abstract
          unique : isProp Correction
          unique (u , p) (w , q) = Σ≡Prop (λ _ → GG.is-set _ _)
            (isInjective→isMono double (P.On.mono h s) (p ∙ sym q))

          solve : OddParity v → Correction
          solve p = T.rec unique (λ z → z) (ker∈im (P.On.exact h s diff)
            (pres· (snd χ) (GG.inv x) y ∙ cong₂ P.MM._·_ (presinv (snd χ) x)
              (p ∙ sym (P.On.hit h s)) ∙ P.MM.·InvL (fst χ x)))

          read : (d : Correction) (α : Map) → ∣ α ∣₂ ≡ fst d → stabilize (correct h α) ≡ v
          read (d , r) α p = sym (comparison-path (correct h α))
            ∙ cong (fst (fst bridge)) (pres· (snd W.E) ∣ h ∣₂ ∣ suspMap 13 α ∣₂
              ∙ cong (x GG.·_) (cong (fst double) p ∙ r)
              ∙ GG.·Assoc x (GG.inv x) y ∙ cong (GG._· y) (GG.·InvR x) ∙ GG.·IdL y)
            ∙ secEq (fst bridge) v

        module Mark (a : AtOne K v) where
          solution : Correction
          solution = solve (O.odd h s v a)

          element : fst D₇
          element = fst solution

          abstract
            specified : (α : Map) → ∣ α ∣₂ ≡ element →
              SphereFibre (correct h α) × AtOne K (stabilize (correct h α))
            specified α e = spherical α , subst (AtOne K) (sym (read solution α e)) a

-- Public results. The only input to the calculation is a pointed
-- S¹⁵ → S⁸ with a mere spherical fibre at the basepoint.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.PrimaryAssembly public using
  (Projection; SphereFibre; K; G; D₇; AtOne; OddTests; TwoChart; module FromProjection)
open import StemSeven.Stable public using (π₇ˢ; sphere≤7; stabilize)
open import StemSeven.HistRunResult public using (UnitHopf; criterion)
open import StemSeven.RealizeClass public using (OddParity; Realized; Spherical)
open RealizeOrders public using (Order; Example)
open OddProjections public using (repeat)
open CorrectProjection public using (correct)

import StemSeven.TwoPrimaryCriterion as Low

import StemSeven.RealizeParity as Images

theorem : (h : Projection) → SphereFibre h → GroupEquiv (ℤGroup/ 240) (π₇ˢ sphere≤7)
theorem = FromProjection.seventh-stem

module Given (h : Projection) (s : SphereFibre h) where
  open FromProjection h s public using (candidate; formula; generator; seventh-stem; seventh-one;
    binary-bound; cardinal-bound; sphere-nine; sphere-seven; sphere-seven-one; σ; period-240;
    specified-projection; hopf-residue; module Residue; divides; original; stable-2; stable-2-one)
  module Correction = CorrectProjection.For.Target.Mark h s candidate generator
  open CorrectProjection.For h s public using (preserves) renaming (spherical to correction-fibre)
  open Images.On h s public using (represent; generators) renaming (iff to spherical-iff)

  abstract
    two-primary : TwoChart
    two-primary = stable-2 binary-bound

    two-one : fst (fst (fst two-primary) (1 , tt)) ≡ pos 225 ℤ[ K ]· σ
    two-one = stable-2-one binary-bound

    at-projection : OddTests K σ → AtOne K σ
    at-projection = original binary-bound

    generator-order : Order 240 candidate
    generator-order = period-240 candidate , divides

  open RealizeOrders.For h s candidate generator generator-order public
    using (full; eighty; forty-eight; sixteen)

  abstract
    generating-projection : T.∥ Σ[ f ∈ Projection ] SphereFibre f × AtOne K (stabilize f) ∥₁
    generating-projection = T.map (λ { (f , p , q) → f , p ,
      subst (AtOne K) (sym q) generator }) (Images.spherical candidate (fst full))

  -- No choice of representative is necessary for this counterexample.
  other : Projection
  other = repeat h 7

  abstract
    other-fibre : SphereFibre other
    other-fibre = OddProjections.For.fibre h s 7

    other-class : stabilize other ≡ pos 15 ℤ[ K ]· σ
    other-class = OddProjections.For.value h 7

    other-order : Order 16 (stabilize other)
    other-order = (cong (pos 16 ℤ[ K ]·_) other-class ∙ sym (multiply K σ 16 15)
      ∙ period-240 σ) , Low.On.divides-sixteen other other-fibre

    other-not-generator : ¬ AtOne K (stabilize other)
    other-not-generator = RealizeOrders.short (stabilize other) other-order

    not-universal : ¬ ((f : Projection) → SphereFibre f → AtOne K (stabilize f))
    not-universal all = other-not-generator (all other other-fibre)
