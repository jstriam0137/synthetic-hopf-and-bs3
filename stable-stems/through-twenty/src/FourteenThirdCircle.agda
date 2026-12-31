{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenThirdCircle where

-- Compare π₁₇(S³) with the 18-skeleton of the circle bundle. The
-- adjacent pairs have absolute incidences 2, 3, 4, 5, 6, 7, 8 and 9.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import StemSeven.TorsionTransfer using (Inverse; inverse)
open import StemSeven.PairCollapse using (inc)
open import StemSeven.EnhancedChain using (Enhanced)
open import SevenIncidence using (Long)
open import EightIncidence using (Model)
import StemSeven.InitialDegree as Initial
import StemSeven.MiddleDegree as Middle
open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
open import Cubical.ZCohomology.Base using (coHom)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
open import StemSeven.ProjectiveExtension using () renaming (L to Loops)
open import StemSeven.WordCoordinates using (D₁; D₄; D₅; encode; ninth; eighth; tenth)
open import StemSeven.JamesPowers using (mul; fifth)
open import CircleWordOrder using (module Step)
import StemSeven.CellChain as Cells
import StemSeven.MiddleOrder as Order
import CircleSixPair
import NineIncidence as Nine
import FourteenCircleLayer as L
open import MooreUnitLayers using (Trivial; module Pair; module By)
open import PrimeCofibreTransfer using (Comparison)
import CircleReadback
open import StemSeven.MooreJamesCell using (R)
open import LoopDetection using (Killed)
open import PrimeBridge using (Part; module Over)

G = π'Gr 16 (S₊∙ 3)
comm = π'-comm 15 {A = S₊∙ 3}

private
  abstract
    power : D₄ ⌣ D₁ ≡ mul 5 D₅
    power = gradedComm-⌣ 8 2 D₄ D₁
      ∙ cong (λ p → subst (λ n → coHom n Loops) p (D₁ ⌣ D₄))
        (isSetℕ _ _ (PlusBis.+'-comm 2 8) refl)
      ∙ transportRefl _ ∙ fifth (fst encode)

  module Ten = Step 8 3 D₄ D₅ ninth eighth tenth power using (annihilate; equivalence)

module On (s : Nine.Model) where
  open Nine.Model s using (previous; a₁₇; a₁₈; compare)
  open Model previous using (earlier; a₁₅; a₁₆)
  open Long earlier using (e; a₁₁; a₁₂; a₁₃; a₁₄)
  open Enhanced e using (t; r₆; e₆; r₈; e₈; a₃; a₄; a₅; a₆; a₇; a₈; a₉; a₁₀)
  module M = Middle.On t r₆ e₆ r₈ e₈
  module A₃ = L.Pair 0 a₄ a₅ (L.first a₃) using (next)
  module A₄ = L.Pair 2 a₆ a₇ A₃.next
  module A₅ = L.Pair 4 a₈ a₉ A₄.next
  module A₆ = L.Pair 6 a₁₀ a₁₁ A₅.next
  module A₇ = L.Pair 8 a₁₂ a₁₃ A₆.next
  module A₈ = L.Pair 10 a₁₄ a₁₅ A₇.next
  module A₉ = L.Pair 12 a₁₆ a₁₇ A₈.next

  module FiveOrder = Order.On 7 a₈ (Cells.On.dim t) a₉ (Nine.Stages.attach 8 a₈ (Cells.On.dim t)) a₁₀
    (Cells.Chain.r t) (Cells.Chain.extends t) (Cells.Chain.read t) (Cells.Chain.connected t)
    3 Ten.equivalence Ten.annihilate

  module B₃ = Pair 0 2 a₄ a₅ M.degree₃
  module B₄ = Pair 2 3 a₆ a₇ M.degree₄
  module B₅ = Pair 4 4 a₈ a₉ FiveOrder.pointed
  module B₆ = Pair 6 5 a₁₀ a₁₁ (CircleSixPair.On.pointed earlier)
  module B₇ = Pair 8 6 a₁₂ a₁₃ (Long.pointed earlier)
  module B₈ = Pair 10 7 a₁₄ a₁₅ (Model.pointed previous)
  module B₉ = Pair 12 8 a₁₆ a₁₇ (Nine.Model.pointed s) using (f; unit)

  read : A₉.B → R
  read = Nine.Stages.read 9 compare ∘ inc a₁₈

  abstract
    connected : isConnectedFun 19 read
    connected = isConnectedComp _ _ 19
      (isConnectedFunSubtr 19 1 _ (Nine.Stages.connected 9 compare))
      (inrConnected 19 (λ _ → tt) a₁₈ (isConnected→isConnectedFun 19 (sphereConnected 18)))

    identify : (x : A₉.B) → GroupEquiv (π'Gr 15 (A₉.B , x)) G
    identify x = CircleReadback.On.equivalence 12 (A₉.B , x) read
      (isConnectedFunSubtr 18 1 read connected)

  module At (p : ℕ) where
    module C = By p
    abstract
      first : Inverse p 2 → Inverse p 3 → Inverse p 4 → Trivial p A₄.B
      first i j k = B₄.erase p k (B₃.erase p j (C.moore 1 2 a₃ (Initial.On.pointed e) i))

      last : Inverse p 8 → Inverse p 9 → Comparison p (B₉.f ∘ B₈.f)
      last i j = C.combine B₈.f B₉.f (B₈.unit p i) (B₉.unit p j)

      after : Inverse p 6 → Inverse p 7 → Inverse p 8 → Inverse p 9 →
        Comparison p (B₉.f ∘ B₈.f ∘ B₇.f ∘ B₆.f)
      after i j k l = C.combine (B₇.f ∘ B₆.f) (B₉.f ∘ B₈.f)
        (C.combine B₆.f B₇.f (B₆.unit p i) (B₇.unit p j)) (last k l)

      all : Inverse p 2 → Inverse p 3 → Inverse p 4 → Inverse p 5 →
        Inverse p 6 → Inverse p 7 → Inverse p 8 → Inverse p 9 → Trivial p A₉.B
      all a b c d i j k l = C.ascend _ (after i j k l) (B₅.erase p d (first a b c))

  module Five where
    module A = B₅.M
    X = P.cofib∙ a₉
    f = B₉.f ∘ B₈.f ∘ B₇.f ∘ B₆.f
    U : Pointed₀
    U = A₉.B , f (pt X)
    abstract
      comparison : Comparison 5 f
      comparison = At.after 5 (inverse 5 6 1 1 refl) (inverse 5 7 3 4 refl)
        (inverse 5 8 2 3 refl) (inverse 5 9 4 7 refl)

      conn : isConnectedFun 4 f
      conn = isConnectedFunSubtr 4 1 f
        (isConnectedComp B₉.f _ 5 A₉.connected (isConnectedComp B₈.f _ 5 A₈.connected
          (isConnectedComp B₇.f B₆.f 5 A₇.connected A₆.connected)))

      small : Trivial 5 A₄.B
      small = At.first 5 (inverse 5 2 3 1 refl) (inverse 5 3 2 1 refl) (inverse 5 4 4 3 refl)

      support : isConnected 5 (typ A.Y)
      support = isConnectedSubtr 5 5 (isConnectedCofib 8 {f = fst A.g}
        (isConnectedFunCancel' (fst A.g) (λ _ → tt) 9
          (isConnected→isConnectedFun 10 (sphereConnected 9))
          (isConnected→isConnectedFun 9 (isConnectedSubtr 9 1 (sphereConnected 9)))))

    Supported = Σ[ q ∈ (typ X → typ A.Y) ] Comparison 5 q
    Answer = Part 5 G comm (π'Gr 15 A.Y)

    abstract
      calculate : Killed 5 (π'Gr 15 A.Y) → Killed 10 (π'Gr 16 A.Y) →
        Supported → T.∥ Answer ∥₁
      calculate low high (q , eq) =
        Over.result 12 5 {A = A.Y} {X = X} {B = U}
          support A₅.next (isConnectedSubtr 3 1 A₉.next) q eq (f , refl) conn comparison 2
          (inverse 5 2 3 1 refl) high low {G = G} comm (identify (pt U))

      compare-five : Killed 5 (π'Gr 15 A.Y) → Killed 10 (π'Gr 16 A.Y) → T.∥ Answer ∥₁
      compare-five low high = T.rec {A = Supported} {P = T.∥ Answer ∥₁}
        T.squash₁ (calculate low high) (B₅.retain 5 small)

  module Seven where
    module A = B₇.M
    X = P.cofib∙ a₁₃
    f = B₉.f ∘ B₈.f
    U : Pointed₀
    U = A₉.B , f (pt X)
    abstract
      comparison : Comparison 7 f
      comparison = At.last 7 (inverse 7 8 1 1 refl) (inverse 7 9 4 5 refl)

      conn : isConnectedFun 4 f
      conn = isConnectedFunSubtr 4 1 f (isConnectedComp B₉.f B₈.f 5 A₉.connected A₈.connected)

      small : Trivial 7 A₆.B
      small = B₆.erase 7 (inverse 7 6 6 5 refl) (B₅.erase 7 (inverse 7 5 3 2 refl)
        (At.first 7 (inverse 7 2 4 1 refl) (inverse 7 3 5 2 refl) (inverse 7 4 2 1 refl)))

      support : isConnected 5 (typ A.Y)
      support = isConnectedSubtr 5 9 (isConnectedCofib 12 {f = fst A.g}
        (isConnectedFunCancel' (fst A.g) (λ _ → tt) 13
          (isConnected→isConnectedFun 14 (sphereConnected 13))
          (isConnected→isConnectedFun 13 (isConnectedSubtr 13 1 (sphereConnected 13)))))

    Supported = Σ[ q ∈ (typ X → typ A.Y) ] Comparison 7 q
    Answer = Part 7 G comm (π'Gr 15 A.Y)

    abstract
      calculate : Killed 7 (π'Gr 15 A.Y) → Killed 7 (π'Gr 16 A.Y) →
        Supported → T.∥ Answer ∥₁
      calculate low high (q , eq) =
        Over.result 12 7 {A = A.Y} {X = X} {B = U}
          support A₇.next (isConnectedSubtr 3 1 A₉.next) q eq (f , refl) conn comparison 1
          (inverse 7 1 1 0 refl) high low {G = G} comm (identify (pt U))

      compare-seven : Killed 7 (π'Gr 15 A.Y) → Killed 7 (π'Gr 16 A.Y) → T.∥ Answer ∥₁
      compare-seven low high = T.rec {A = Supported} {P = T.∥ Answer ∥₁}
        T.squash₁ (calculate low high) (B₇.retain 7 small)
