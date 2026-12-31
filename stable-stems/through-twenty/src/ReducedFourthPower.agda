{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ReducedFourthPower where

-- A fourth reduced power for integral degree-ten classes. With
-- the chosen sign it restricts in degree eight to twice the cube.

open import Cubical.Foundations.Prelude
open import Cubical.ZCohomology.Base

private module CubeTwoDeloop where
  -- For even degree d one can construct the reduced operation
  -- P^(d/2) on integral inputs up to degree d+2. Its restriction
  -- two degrees down is twice the reduced cube. The construction
  -- uses no additional choice of additivity homotopies.

  private module CubeExpansion where
    -- An integral pointwise binomial identity. Its three mixed terms
    -- will disappear after looping the mod-three reduction.
    open import Cubical.Data.Nat using (ℕ; isSetℕ; module PlusBis)
    open import Cubical.Data.Sum.Base using (inl)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.ZCohomology.RingStructure.CupProduct
    open import Cubical.ZCohomology.RingStructure.RingLaws
    open import Cubical.ZCohomology.RingStructure.GradedCommutativity
    open PlusBis

    module On (d : ℕ) (exchange : (x y : coHomK d) → x ⌣ₖ y ≡ y ⌣ₖ x) where
      cube : coHomK d → coHomK (d +' (d +' d))
      cube x = x ⌣ₖ (x ⌣ₖ x)
      mixed : coHomK d → coHomK d → coHomK (d +' (d +' d))
      mixed x y = (x +ₖ y) ⌣ₖ (x ⌣ₖ y)

      private
        reorder : (n : ℕ) (a b c d : coHomK n) →
          (a +ₖ b) +ₖ (c +ₖ d) ≡ (a +ₖ c) +ₖ (b +ₖ d)
        reorder n a b c d = sym (assocₖ n a b (c +ₖ d)) ∙ cong (a +ₖ_)
          (assocₖ n b c d ∙ cong (_+ₖ d) (commₖ n b c) ∙ sym (assocₖ n c b d))
          ∙ assocₖ n a c (b +ₖ d)
        abstract
          swap : (x y z : coHomK d) → x ⌣ₖ (y ⌣ₖ z) ≡ y ⌣ₖ (x ⌣ₖ z)
          swap x y z = assoc-⌣ₖ d d d x y z
            ∙ cong (λ u → subst coHomK (sym (+'-assoc d d d)) (u ⌣ₖ z)) (exchange x y)
            ∙ sym (assoc-⌣ₖ d d d y x z)

          square : (x y : coHomK d) →
            (x +ₖ y) ⌣ₖ (x +ₖ y) ≡ ((x ⌣ₖ x) +ₖ (y ⌣ₖ y)) +ₖ ((x ⌣ₖ y) +ₖ (x ⌣ₖ y))
          square x y = rightDistr-⌣ₖ d d x y (x +ₖ y)
            ∙ cong₂ _+ₖ_ (leftDistr-⌣ₖ d d x x y) (leftDistr-⌣ₖ d d y x y
              ∙ commₖ (d +' d) _ _ ∙ cong ((y ⌣ₖ y) +ₖ_) (exchange y x))
            ∙ reorder (d +' d) _ _ _ _

          cross : (x y : coHomK d) → (x ⌣ₖ (y ⌣ₖ y)) +ₖ (y ⌣ₖ (x ⌣ₖ x)) ≡ mixed x y
          cross x y = commₖ (d +' (d +' d)) _ _ ∙ cong₂ _+ₖ_
            (swap y x x ∙ cong (x ⌣ₖ_) (exchange y x)) (swap x y y)
            ∙ sym (rightDistr-⌣ₖ d (d +' d) x y (x ⌣ₖ y))

          parts : (x y : coHomK d) → (x +ₖ y) ⌣ₖ ((x ⌣ₖ x) +ₖ (y ⌣ₖ y))
            ≡ (cube x +ₖ cube y) +ₖ mixed x y
          parts x y = rightDistr-⌣ₖ d (d +' d) x y _
            ∙ cong₂ _+ₖ_ (leftDistr-⌣ₖ d (d +' d) x _ _) (leftDistr-⌣ₖ d (d +' d) y _ _ ∙ commₖ (d +' (d +' d)) _ _)
            ∙ reorder (d +' (d +' d)) _ _ _ _ ∙ cong ((cube x +ₖ cube y) +ₖ_) (cross x y)

      abstract
        expand : (x y : coHomK d) → cube (x +ₖ y)
          ≡ (cube x +ₖ cube y) +ₖ (mixed x y +ₖ (mixed x y +ₖ mixed x y))
        expand x y = cong ((x +ₖ y) ⌣ₖ_) (square x y)
          ∙ leftDistr-⌣ₖ d (d +' d) (x +ₖ y) _ _
          ∙ cong₂ _+ₖ_ (parts x y) (leftDistr-⌣ₖ d (d +' d) (x +ₖ y) (x ⌣ₖ y) (x ⌣ₖ y))
          ∙ sym (assocₖ (d +' (d +' d)) (cube x +ₖ cube y) (mixed x y) _)

  private module OddCrossEffect where
    -- Below the first possible cubic term, all third differences vanish.
    -- Consequently the odd part of any pointed operation is additive.
    open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
    import Cubical.Foundations.Path
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.ZCohomology.Properties using (isConnectedKn)
    open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)

    module Bound (m : ℕ) (T : Pointed₀)
      (level : isOfHLevel (suc (suc m) + (suc m + suc m)) (typ (Ω T))) where
      private
        X = coHomK (suc m)
        K = coHomK-ptd (suc m)
        o = 0ₖ (suc m)
        L = typ (Ω T)
        small : isOfHLevel (suc (suc m + suc m)) (K →∙ Ω T)
        small = isConnected→∙ {A = K} {B = Ω T} (suc (suc m)) (suc m + suc m) (isConnectedKn m) level

        tiny : isOfHLevel (suc (suc m)) (K →∙ (K →∙ Ω T ∙))
        tiny = isConnected→∙ {A = K} {B = (K →∙ Ω T ∙)} (suc (suc m)) (suc m) (isConnectedKn m) small

      module Vanish (h : X → X → X → L)
        (first : (y z : X) → h o y z ≡ refl)
        (second : (x z : X) → h x o z ≡ refl)
        (third : (x y : X) → h x y o ≡ refl) where
        private
          A : X → K →∙ (K →∙ Ω T ∙)
          A x = (λ y → h x y , third x y) ,
            →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (second x))

        abstract
          zero : (x y z : X) → h x y z ≡ refl
          zero x y z = cong (λ a → fst (fst a y) z) eq ∙ first y z
            where
            eq : A x ≡ A o
            eq = cong (Tr.rec tiny A) (isContr→isProp (isConnectedKn m) Tr.∣ x ∣ₕ Tr.∣ o ∣ₕ)

    open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; lCancel; rCancel; assoc; symDistr)
    open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
    open import Cubical.Homotopy.Loopspace using (Ω)
    module On (m : ℕ) (T : Pointed₀)
      (level : isOfHLevel (suc (suc m) + (suc m + suc m)) (typ (Ω T)))
      (commute : (p q : typ (Ω T)) → p ∙ q ≡ q ∙ p)
      (u : coHomK-ptd (suc m) →∙ Ω T) where
      private
        X = coHomK (suc m)
        o = 0ₖ (suc m)
        L = typ (Ω T)
        f = fst u
        n = -ₖ_ {n = (suc m)}
        module A = Bound m T level using (module Vanish)

        d : X → X → L
        d x y = sym (f x ∙ f y) ∙ f (x +ₖ y)
        h : X → X → X → L
        h x y z = sym (d x y ∙ d x z) ∙ d x (y +ₖ z)

        right : (x : X) → d x o ≡ refl
        right x = cong₂ (λ (p q : L) → sym p ∙ q)
          (cong (f x ∙_) (snd u) ∙ sym (rUnit _)) (cong f (rUnitₖ (suc m) x)) ∙ lCancel _
        swap : (x y : X) → d x y ≡ d y x
        swap x y = cong₂ (λ (p q : L) → sym p ∙ q) (commute (f x) (f y)) (cong f (commₖ (suc m) x y))
        left : (x : X) → d o x ≡ refl
        left x = swap o x ∙ right x

        first : (y z : X) → h o y z ≡ refl
        first y z = cong₂ (λ (p q : L) → sym p ∙ q)
          (cong₂ _∙_ (left y) (left z) ∙ sym (rUnit refl)) (left (y +ₖ z)) ∙ lCancel _
        second : (x z : X) → h x o z ≡ refl
        second x z = cong₂ (λ (p q : L) → sym p ∙ q)
          (cong (_∙ d x z) (right x) ∙ sym (lUnit _)) (cong (d x) (lUnitₖ (suc m) z)) ∙ lCancel _
        third : (x y : X) → h x y o ≡ refl
        third x y = cong₂ (λ (p q : L) → sym p ∙ q)
          (cong (d x y ∙_) (right x) ∙ sym (rUnit _)) (cong (d x) (rUnitₖ (suc m) y)) ∙ lCancel _

        module V = A.Vanish h first second third using (zero)

        abstract
          bilinear : (x y z : X) → d x y ∙ d x z ≡ d x (y +ₖ z)
          bilinear x y z = rUnit _ ∙ cong ((d x y ∙ d x z) ∙_) (sym (V.zero x y z))
            ∙ compPathl-cancel _ _

          negative : (x y : X) → d x (n y) ≡ sym (d x y)
          negative x y = sym (compPathl-cancel (sym (d x y)) (d x (n y)))
            ∙ cong (sym (d x y) ∙_) (bilinear x y (n y) ∙ cong (d x) (rCancelₖ (suc m) y) ∙ right x)
            ∙ sym (rUnit _)

          simultaneous : (x y : X) → d (n x) (n y) ≡ d x y
          simultaneous x y = negative (n x) y ∙ cong sym (swap (n x) y ∙ negative y x) ∙ swap y x

          arithmetic : (a b c e t : L) → ((a ∙ b) ∙ t) ∙ sym ((c ∙ e) ∙ t) ≡ (a ∙ sym c) ∙ (b ∙ sym e)
          arithmetic a b c e t = cong (((a ∙ b) ∙ t) ∙_) (symDistr (c ∙ e) t)
            ∙ assoc _ _ _ ∙ cong (_∙ sym (c ∙ e)) (compPathr-cancel (sym t) (a ∙ b))
            ∙ cong ((a ∙ b) ∙_) (symDistr c e)
            ∙ assoc (a ∙ b) (sym e) (sym c)
            ∙ cong (_∙ sym c) (sym (assoc a b (sym e)))
            ∙ sym (assoc a (b ∙ sym e) (sym c))
            ∙ cong (a ∙_) (commute (b ∙ sym e) (sym c))
            ∙ assoc a (sym c) (b ∙ sym e)

      odd : coHomK-ptd (suc m) →∙ Ω T
      odd = (λ x → f x ∙ sym (f (n x))) , cong (λ z → f o ∙ sym (f z)) -0ₖ ∙ rCancel (f o)

      abstract
        additive : (x y : X) → fst odd (x +ₖ y) ≡ fst odd x ∙ fst odd y
        additive x y = cong₂ (λ p q → p ∙ sym q)
          (sym (compPathl-cancel (f x ∙ f y) (f (x +ₖ y))))
          (cong f (-distrₖ (suc m) x y)
            ∙ sym (compPathl-cancel (f (n x) ∙ f (n y)) (f (n x +ₖ n y)))
            ∙ cong ((f (n x) ∙ f (n y)) ∙_) (simultaneous x y))
          ∙ arithmetic (f x) (f y) (f (n x)) (f (n y)) (d x y)

  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Homogeneous
  open import Cubical.Foundations.HLevels
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; module PlusBis)
  open import Cubical.Homotopy.Loopspace using (Ω; Ω→; EH)
  open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_)
  open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
  open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
  open import Cubical.ZCohomology.RingStructure.RingLaws using (0ₖ-⌣ₖ)
  open import StemSeven.BinaryDeloopK using (Additive)
  open import StemSeven.LoopCoefficient using (triple)
  open import StemSeven.ReducedPowerLoops using (step)
  import StemSeven.BinaryDeloopK as D
  import OddLoopProducts

  open PlusBis

  module At (k : ℕ) where
    d = suc k
    m = d +' (d +' d)
    module On (exchange : (x y : coHomK d) → x ⌣ₖ y ≡ y ⌣ₖ x)
        (Y : Pointed₀)
        (l₀ : isOfHLevel (suc d + suc d + suc d) (typ (Ω (Ω Y))))
        (l₁ : isOfHLevel (suc (suc d) + (suc d + suc d)) (typ (Ω (Ω Y))))
        (l₂ : isOfHLevel (suc (suc d) + suc (suc d) + suc (suc d)) (typ (Ω Y)))
        (op : coHomK-ptd m →∙ Ω (Ω (Ω Y)))
        (add : Additive m (Ω (Ω Y)) op)
        (three : (x : coHomK m) → fst op (triple x) ≡ refl) where
      open CubeExpansion.On d exchange
      p₀ : coHomK-ptd d →∙ Ω (Ω (Ω Y))
      p₀ = (λ x → fst op (cube x)) ,
        cong (fst op) (0ₖ-⌣ₖ d (d +' d) (0ₖ d ⌣ₖ 0ₖ d)) ∙ snd op

      abstract
        additive : Additive d (Ω (Ω Y)) p₀
        additive x y = cong (fst op) (expand x y) ∙ add (cube x +ₖ cube y) _
          ∙ cong₂ _∙_ (add (cube x) (cube y)) (three (mixed x y))
          ∙ sym (rUnit _)

      private
        module A = D.On d (Ω (Ω Y)) l₀ p₀ additive
        module B = OddCrossEffect.On d (Ω Y) l₁ (EH {A = Y} 0) A.operation using (additive; odd)
        module C = D.On (suc d) (Ω Y) l₂ B.odd B.additive using (loops; operation)
      open C public using (operation)

      abstract
        single : step (suc d) operation ≡ B.odd
        single = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt C.loops)

        value : (x : coHomK d) → fst (step d (step (suc d) operation)) x ≡
          fst op (cube x +ₖ cube x)
        value x = cong (λ u → fst (step d u) x) single
          ∙ OddLoopProducts.At.correction k A.operation B.odd (λ _ → refl) (Kn→ΩKn+1 d x)
          ∙ cong₂ _∙_ (A.loops x) (A.loops x)
          ∙ sym (add (cube x) (cube x))

private module CubicReduction where
  -- Three loops on the universal coefficient map provide a concrete
  -- reduction modulo three in every positive input degree.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.HLevels
  open import Cubical.Homotopy.Connected
  open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
  open import StemSeven.LineCartan using (pointed)
  open import StemSeven.ReducedPowerLoops using (step)
  open import TernaryCoefficientTower using (module Top; module Lower; module Coeff)

  module From (n : ℕ) where
    module X = Top (2 + n) using (module A; Y; initial)
    open X public using (Y)

    module A = Lower X.initial using (module D; exponent; next)
    module B = Lower A.next using (module D; next)
    module C = Lower B.next using (module D)
    open C.D public using (op; three; add)
    primary = A.D.op

    abstract
      connected : isConnected (5 + n) (typ Y)
      connected = X.A.connected
      level : isOfHLevel (6 + n) (typ Y)
      level = X.A.truncated

      raw : (x : coHomK (3 + n)) → fst primary x ≡ cong X.A.ρ (Kn→ΩKn+1 (3 + n) x)
      raw x = A.D.loop x ∙ sym (doubleCompPath-filler refl (cong X.A.ρ (Kn→ΩKn+1 (3 + n) x)) refl)

      two : step (1 + n) (step (2 + n) primary) ≡ op
      two = cong (step (1 + n)) (sym (pointed _ _ B.D.loop)) ∙ sym (pointed _ _ C.D.loop)

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
open import Cubical.Data.Sum.Base using (inl)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
open import StemSeven.ReducedPowerLoops using (step)

open PlusBis

module R = CubicReduction.From 23
V = Ω R.Y
private
  abstract
    exchange : (x y : coHomK 8) → x ⌣ₖ y ≡ y ⌣ₖ x
    exchange x y = gradedComm'-⌣ₖ 8 8 x y ∙ -ₖ'-gen-inl-left 8 8 tt (inl tt) _
      ∙ cong (λ p → subst coHomK p (y ⌣ₖ x)) (isSetℕ _ _ (+'-comm 8 8) refl)
      ∙ transportRefl _
    level : isOfHLevel 28 (typ V)
    level = isOfHLevelPath' 28 R.level _ _
    base : isOfHLevel 27 (typ (Ω V))
    base = isOfHLevelPath' 27 level _ _

  module B = CubeTwoDeloop.At.On 7 exchange R.Y base (isOfHLevelPlus 1 base)
    (isOfHLevelPlus 2 level) R.op R.add R.three using (operation; value)

cube : coHomK 8 → coHomK 24
cube x = x ⌣ₖ (x ⌣ₖ x)

opaque
  operation : coHomK-ptd 10 →∙ V
  operation = B.operation

  value : (x : coHomK 8) → fst (step 8 (step 9 operation)) x ≡
    fst R.op (cube x +ₖ cube x)
  value = B.value
