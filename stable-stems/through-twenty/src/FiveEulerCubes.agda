{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiveEulerCubes where

-- Read the reduction of the product of five Euler cubes by taking
-- four slant products, then applying the integral CP³ coordinate.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.RingStructure.CupProduct
open import CubeCupProduct using (cube; K)

private module EulerSlant where
  -- Slanting by the Euler cube in a product of complex projective
  -- three-spaces. The class with one factor removed inherits the
  -- vanishing of its reduction, and the coefficient descends six steps.

  open import Cubical.Data.Sum.Base using (inl; inr)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn using (S₊)
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Connected
  open import Cubical.ZCohomology.GroupStructure
  open import Cubical.ZCohomology.Properties using (isConnectedKn)
  open import Cubical.ZCohomology.RingStructure.RingLaws using (rightDistr-⌣ₖ; 0ₖ-⌣ₖ)
  open import StemSeven.LoopCoefficient using (triple)
  open import StemSeven.CubeGenerator as Gen using (X; dimension; c)
  open import StemSeven.CubeQuotient using (chart; unit; q; detect)
  open import StemSeven.JamesDimension using (Dimension; section-connectivity)
  open import StemSeven.CubeKernel using (Exact)
  open import TernaryCoefficientTower using (Coeff; module Coeff; module Lower; iterate)
  open import RaiseFirstPower using (Loops)
  open import HigherTernaryKernel using (module Step)
  import SphericalSlant
  import StemSeven.ReductionValues as R

  opaque
    unfolding iterate
    descend : (n k : ℕ) {Y : Pointed₀} (a : Coeff (k + n) Y) →
      Exact (suc (k + n)) Y (Coeff.op a) → Exact (suc n) (Loops k Y) (Coeff.op (iterate n k a))
    descend n zero a ex = ex
    descend n (suc k) a ex = descend n k (Lower.next a) (Step.descend a ex)

  module In (n : ℕ) (V : Pointed₀) (b : Coeff (7 + n) V) where
    d = suc n
    module A = Lower b using (module D; next)
    module C = Coeff A.next using (op; reduction; three)
    next = iterate d 5 A.next
    module D = Lower next
    red = fst C.op
    ρ = fst (Coeff.op D.next)

    opaque
      unfolding iterate
      exact : Exact (6 + d) (Ω V) C.op → Exact d (Loops 6 (Ω V)) (Coeff.op D.next)
      exact = descend n 6 A.next

      six : (v : coHomK d) → ((s : S₊ 6) → red (_⌣ₖ_ {n = 6} {m = d} Tr.∣ s ∣ₕ v) ≡ refl) → ρ v ≡ refl
      six v h = SphericalSlant.On.slant n 5 A.next v h

    private
      abstract
        connected : isConnected (7 + d) (typ (Ω V))
        connected = isConnectedFun→isConnected (7 + d) (isConnectedFunCancel (fst C.op) (λ _ → tt)
          (6 + d) (isConnectedFunSubtr (6 + d) 1 _ C.reduction)
          (isConnected→isConnectedFun (7 + d) (isConnectedKn (6 + n))))

    module Pair (a : X → K) (u : ST.∣ a ∣₂ ≡ c) {Y : Type₀} (dim : Dimension d Y) (g : Y → coHomK d) where
      v : X → coHomK 6
      v x = cube (a x)
      private
        W : Pointed₀
        W = (Y → typ V) , (λ _ → pt V)
        h : coHomK 6 → pt W ≡ pt W
        h r i y = red (r ⌣ₖ g y) i
        plus : (x y : coHomK 6) → h (x +ₖ y) ≡ h x ∙ h y
        plus x y i j t = (cong red (rightDistr-⌣ₖ 6 d x y (g t))
          ∙ A.D.add (x ⌣ₖ g t) (y ⌣ₖ g t)) i j
        nil : (x : coHomK 6) → h (triple x) ≡ refl
        nil x i j t = (cong red (rightDistr-⌣ₖ 6 d x (x +ₖ x) (g t)
          ∙ cong ((x ⌣ₖ g t) +ₖ_) (rightDistr-⌣ₖ 6 d x x (g t))) ∙ C.three (x ⌣ₖ g t)) i j
        z : h (0ₖ 6) ≡ refl
        z i j t = (cong red (0ₖ-⌣ₖ 6 d (g t)) ∙ snd C.op) i j
        e : S₊ 6 → coHomK 6
        e t = Tr.∣ t ∣ₕ
        r : X → coHomK 6
        r x = e (q x)
        module B = R.At X 6 W h plus nil z chart r v
        H : S₊ 6 → Y → typ (Ω V)
        H t y = red (e t ⌣ₖ g y)

      abstract
        down : ((x : X) (y : Y) → red (v x ⌣ₖ g y) ≡ refl) → T.∥ ((y : Y) → ρ (g y) ≡ refl) ∥₁
        down p = T.rec T.squash₁ (λ t → T.map
          (λ j y → six (g y) (λ s → funExt⁻ (j s) y))
          (detect (Y → typ (Ω V)) (section-connectivity d dim 7 (λ _ → typ (Ω V)) (λ _ → connected))
            H (λ _ _ → refl) (λ x → funExt (choose t x))))
          (B.classify (cong (fst (fst chart)) (cong Gen.cube u) ∙ unit))
          where
          choose : B.Cases → (x : X) (y : Y) → H (q x) y ≡ refl
          choose (inl a) x y i j = a x i j y
          choose (inr (inl a)) x y = (λ i j → a x i j y) ∙ p x y
          choose (inr (inr a)) x y = (λ i j → a x i j y) ∙ cong sym (p x y)

open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_; _+ₕ_)
open import StemSeven.CubeGenerator as Gen using (X; dimension; c; survives)
open import StemSeven.CubeSuspension using (Div)
open import StemSeven.JamesDimension using (Dimension)
open import SixfoldTest using (product)
open import TernaryCoefficientTower using (module Coeff)
open import TernaryCartan using (module C)
import HigherTernaryKernel
import HighFirstPower

private
  module A = EulerSlant.In 23 _ HighFirstPower.B.next using (module Pair; exact; next)
  module B = EulerSlant.In 17 _ A.next using (module Pair; exact; next)
  module D = EulerSlant.In 11 _ B.next
  module E = EulerSlant.In 5 _ D.next using (module D; module Pair; exact; ρ)
  module Red = Coeff C.next using (op)

  X₂ = X × X
  X₃ = X × X₂
  X₄ = X × X₃
  d₂ : Dimension 12 X₂
  d₂ = product {m = 6} {n = 6} dimension dimension
  d₃ : Dimension 18 X₃
  d₃ = product {m = 6} {n = 12} dimension d₂
  d₄ : Dimension 24 X₄
  d₄ = product {m = 6} {n = 18} dimension d₃

module At (a : X → K) (u : ST.∣ a ∣₂ ≡ c) where
  v : X → coHomK 6
  v x = cube (a x)
  pair : X₂ → coHomK 12
  pair (x , y) = v x ⌣ₖ v y
  tri : X₃ → coHomK 18
  tri (x , y) = v x ⌣ₖ pair y
  four : X₄ → coHomK 24
  four (x , y) = v x ⌣ₖ tri y
  five : X → X₄ → coHomK 30
  five x y = v x ⌣ₖ four y

  private
    module A₁ = A.Pair a u d₄ four using (down)
    module B₁ = B.Pair a u d₃ tri using (down)
    module D₁ = D.Pair a u d₂ pair using (down)
    module E₁ = E.Pair a u dimension v using (down)

    abstract
      bottom : ((x : X) → E.ρ (v x) ≡ refl) → ⊥
      bottom r = survives (subst (λ b → Div 6 (Gen.cube b +ₕ Gen.cube b)) u
        (E.exact (D.exact (B.exact (A.exact HigherTernaryKernel.exact))) X dimension
          (λ x → v x +ₖ v x) (λ x → E.D.D.add (v x) (v x)
            ∙ cong₂ _∙_ (r x) (r x) ∙ sym (rUnit refl))))

  abstract
    nonzero : ((x : X) (y : X₄) → fst Red.op (five x y) ≡ refl) → ⊥
    nonzero p = T.rec isProp⊥ (λ b → T.rec isProp⊥ (λ d → T.rec isProp⊥ (λ e →
      T.rec isProp⊥ bottom (E₁.down (λ x y → e (x , y))))
      (D₁.down (λ x y → d (x , y)))) (B₁.down (λ x y → b (x , y)))) (A₁.down p)
