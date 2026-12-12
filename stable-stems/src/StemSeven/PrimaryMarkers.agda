{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.PrimaryMarkers where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)

private
  module FibreCandidate where
    -- Double suspension identifies a unique preimage of twice the
    -- candidate. Its first 120 multiples in π₁₄(S⁷) are distinct.
    open import Cubical.Foundations.Equiv using (fiber; invEq; secEq)
    open import Cubical.Functions.Embedding using (_↪_; isEmbedding→hasPropFibers; injEmbedding)
    open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-assoc; ·-comm; inj-sm·; snotz)
    open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; ≡remainder+quotient; zero-charac-gen; <→mod≡id)
    open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
    open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemThree.FiniteFamilyBound using (Bound)
    open import StemThree.TwoPrimaryReadout using (multiply)
    import StemSeven.Cyclic240 as Cy
    open import StemSeven.Projection using (D₇; G; Projection; SphereFibre)
    open import StemSeven.Stable using (K; bridge)
    import StemSeven.Parity as P
    import StemSeven.Divisibility as D

    private
      halve : (n : ℕ) → (n · 2) mod 240 ≡ 0 → n mod 120 ≡ 0
      halve n p = cong (_mod 120) (inj-sm· {m = 1} {l = n} {n = 120 · k}
          (·-comm 2 n ∙ sym (≡remainder+quotient 240 (n · 2))
            ∙ cong (_+ (240 · k)) p ∙ sym (·-assoc 2 120 k)) ∙ ·-comm 120 k)
        ∙ zero-charac-gen 120 k
        where k = quotient (n · 2) / 240

    module For (h : Projection) (s : SphereFibre h) (v : fst K) (d : D.On.Detects K v 240) where
      private
        module H = GroupStr (snd D₇)
        module V = GroupStr (snd G)
        f = GroupEquiv→GroupHom bridge
        g = invEq (fst bridge) v
        mono = isInjective→isMono P.double (P.On.mono h s)
        liftD : fiber (fst P.double) (pos 2 ℤ[ G ]· g)
        liftD = T.rec (isEmbedding→hasPropFibers (injEmbedding V.is-set mono) _)
          (λ e → e) (P.On.doubles h s g)

      element : fst D₇
      element = fst liftD
      module Test = D.On D₇ element

      abstract
        double : fst f (fst P.double element) ≡ pos 2 ℤ[ K ]· v
        double = cong (fst f) (snd liftD) ∙ homPresℤ· f g (pos 2)
          ∙ cong (pos 2 ℤ[ K ]·_) (secEq (fst bridge) v)

        divides : Test.Detects 120
        divides n p = halve n (d (n · 2) (multiply K v n 2
          ∙ cong (pos n ℤ[ K ]·_) (sym double)
          ∙ sym (homPresℤ· send element (pos n)) ∙ cong (fst send) p
          ∙ IsGroupHom.pres1 (snd send)))
          where
          send : GroupHom D₇ K
          send = compGroupHom P.double f

        apart : Test.Apart 119
        apart (i , p) e = snotz (sym (<→mod≡id (suc i) 120 (<ᵗ→< {n = suc i} {m = 120} p))
          ∙ divides (suc i) e)

      powers : Fin 120 ↪ fst D₇
      powers = (λ i → Test.multiple (fst i)) , injEmbedding H.is-set
        (λ {i j} e → toℕ-injective {k = 120} (Test.distinct 119 apart i j e))
      module Under (b : Bound 120 (fst D₇)) where
        private
          module F = Cy.Distinct.From D₇ element 119 b
            (λ {i j} e → toℕ-injective {k = 120} (Test.distinct 119 apart i j e))
        chart : GroupEquiv (ℤGroup/ 120) D₇
        chart = F.equivalence
        at-one : fst (fst chart) (1 , tt) ≡ element
        at-one = H.·IdR element

private
  module PrimaryTwoChart where
    -- A marked chart for K[16384] follows from the bound on K[32].
    -- Conversely even an unmarked chart implies the small-kernel test.
    open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
    open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm; ·-identityˡ; snotz)
    open import Cubical.Data.Nat.Mod using (_mod_; <→mod≡id; mod-idempotent; mod·mod≡mod)
    open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
    open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
    open import Cubical.Functions.Embedding using (_↪_; injEmbedding)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
    open import StemThree.BoundTransfers using (group-equiv-bound; fin-bound)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemSeven.Stable using (K)
    open import StemSeven.StableSplit using (Period)
    open import StemSeven.StableTorsion using (module Stable)
    open import StemSeven.StableBounds using (binary)
    open import StemSeven.LocalTests using (Binary)
    import StemSeven.Divisibility as D
    import StemSeven.Cyclic240 as C

    Part = Stable.group 16384
    Chart = GroupEquiv (ℤGroup/ 16) Part
    private
      module H = GroupStr (snd Part)
      module V = GroupStr (snd K)
      incl : GroupHom Part K
      incl = fst , makeIsGroupHom (λ _ _ → refl)
      extend : fst (Stable.group 32) → fst Part
      extend (x , p) = x , (multiply K x 512 32
        ∙ cong (pos 512 ℤ[ K ]·_) p ∙ rUnitℤ· K (pos 512))

    abstract
      necessary : Chart → Binary
      necessary c l f = T.map (λ { (label , sound) → label , λ i j p →
        kerGroup≡ (Stable.scale 32) (cong fst (sound i j p)) })
        (group-equiv-bound c (fin-bound 16) l (λ i → extend (f i)))

    module On (period : Period K 737280) (σ : fst K) (d : D.On.Detects K σ 16) where
      private
        abstract
          hit : pos 16384 ℤ[ K ]· (pos 225 ℤ[ K ]· σ) ≡ V.1g
          hit = sym (multiply K σ 16384 225) ∙ multiply K σ 5 737280
            ∙ cong (pos 5 ℤ[ K ]·_) (period σ) ∙ rUnitℤ· K (pos 5)

      y : fst Part
      y = pos 225 ℤ[ K ]· σ , hit
      module M = D.On Part y
      abstract
        detect : M.Detects 16
        detect n p = sym (mod-idempotent {n = 16} n)
          ∙ cong (_mod 16) (sym (·-identityˡ (n mod 16)))
          ∙ sym (mod·mod≡mod 16 225 n)
          ∙ d (225 · n) (cong (λ k → pos k ℤ[ K ]· σ) (·-comm 225 n)
            ∙ multiply K σ n 225 ∙ sym (homPresℤ· incl y (pos n)) ∙ cong fst p)
        apart : M.Apart 15
        apart (i , u) p = snotz (sym (<→mod≡id (suc i) 16 (<ᵗ→< {n = suc i} {m = 16} u))
          ∙ detect (suc i) p)
        distinct : {i j : Fin 16} → M.multiple (fst i) ≡ M.multiple (fst j) → i ≡ j
        distinct {i} {j} e = toℕ-injective {k = 16} (M.distinct 15 apart i j e)

      powers : Fin 16 ↪ fst Part
      powers = (λ i → M.multiple (fst i)) , injEmbedding H.is-set distinct

      module From (b : Binary) where
        private module F = C.Distinct.From Part y 15 (binary b) distinct
        chart : Chart
        chart = F.equivalence
        at-one : fst (fst (fst chart) (1 , tt)) ≡ pos 225 ℤ[ K ]· σ
        at-one = cong fst (H.·IdR y)

      abstract
        iff : T.∥ Chart ∥₁ ≃ Binary
        iff = propBiimpl→Equiv T.squash₁ (isPropBound 16 _)
          (T.rec (isPropBound 16 _) necessary) (λ b → T.∣ From.chart b ∣₁)

-- Keep the proofs abstract over the class in the sphere spectrum.
-- A sharp size bound forces a marked stable chart and a marked
-- fibre chart, with compatible values at 1.
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Functions.Embedding using (_↪_)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (isPropBound; Bound)
open import StemThree.BoundTransfers using (group-equiv-bound; fin-bound)
open import StemSeven.Client using (K; D₇; Projection; SphereFibre; Stem; StableStem; FibreCalculation; AtOne; unique)
open import StemSeven.CoprimeSplit using (product)
open import StemSeven.StableTorsion using (module Stable)
open import StemSeven.StableSplit using (Period)
open import StemSeven.LocalTests using (Binary; Ternary)
open import StemSeven.Divisibility using (module On)

import StemSeven.Main as M
import StemSeven.Stable as St

TwoChart = GroupEquiv (ℤGroup/ 16) (Stable.group 16384)
ThreeChart = GroupEquiv (ℤGroup/ 3) (Stable.group 9)

private
  Pair : Group₀ → Group₀ → Group₀
  Pair U V = DirProd (ℤGroup/ 5) (DirProd U V)
  abstract
    left : (A B C : Group₀) → GroupEquiv A B → GroupEquiv (Pair B C) K → GroupEquiv (Pair A C) K
    left A B C e f = compGroupEquiv (product (idGroupEquiv {G = ℤGroup/ 5})
      (product e (idGroupEquiv {G = C}))) f

    right : (A B C : Group₀) → GroupEquiv B C → GroupEquiv (Pair A C) K → GroupEquiv (Pair A B) K
    right A B C e f = compGroupEquiv (product (idGroupEquiv {G = ℤGroup/ 5})
      (product (idGroupEquiv {G = A}) e)) f

module Charts (σ : fst K) (period : Period K 737280) (det : On.Detects K σ 16)
  (refined : GroupEquiv (Pair (Stable.group 9) (Stable.group 16384)) K)
  (P : Type₀) (prop : isProp P) (boundary : Ternary → P) (stable-3 : P → ThreeChart) where
  module AtTwoPrimary = PrimaryTwoChart.On period σ det
  abstract
    two-chart-iff : T.∥ TwoChart ∥₁ ≃ Binary
    two-chart-iff = AtTwoPrimary.iff

    three-chart-iff : T.∥ ThreeChart ∥₁ ≃ P
    three-chart-iff = propBiimpl→Equiv T.squash₁ prop
      (T.rec prop λ (e : ThreeChart) → boundary (group-equiv-bound e (fin-bound 3)))
      (λ n → T.∣ stable-3 n ∣₁)

    stable-2 : Binary → TwoChart
    stable-2 = AtTwoPrimary.From.chart

    stable-2-one : (b : Binary) →
      fst (fst (fst (stable-2 b)) (1 , tt)) ≡ pos 225 ℤ[ K ]· σ
    stable-2-one = AtTwoPrimary.From.at-one

    with-two : Binary → GroupEquiv (Pair (Stable.group 9) (ℤGroup/ 16)) K
    with-two b = right (Stable.group 9) (ℤGroup/ 16) (Stable.group 16384) (stable-2 b) refined

    with-three : P → GroupEquiv (Pair (ℤGroup/ 3) (Stable.group 16384)) K
    with-three n = left (ℤGroup/ 3) (Stable.group 9) (Stable.group 16384) (stable-3 n) refined

module Marked (h : Projection) (s : SphereFibre h) (v : fst K)
  (d : On.Detects K v 240) (P : Type₀) (prop : isProp P)
  (read : T.∥ StableStem ∥₁ → P) (give : P → AtOne K v) where
  module Fibre = FibreCandidate.For h s v d
  private module Transfer = M.On h s
  abstract
    mark : T.∥ StableStem ∥₁ → AtOne K v
    mark r = give (read r)

    candidate-iff : AtOne K v ≃ P
    candidate-iff = propBiimpl→Equiv (unique K v) prop (λ e → read T.∣ fst e ∣₁) give

    fibre-powers : Fin 120 ↪ fst D₇
    fibre-powers = Fibre.powers

    fibre-upper : P → Bound 120 (fst D₇)
    fibre-upper p = group-equiv-bound
      (Transfer.to-fibre-stable (fst (give p))) (fin-bound 120)

    fibre-upper-iff : Bound 120 (fst D₇) ≃ P
    fibre-upper-iff = propBiimpl→Equiv (isPropBound 120 _) prop
      (λ b → read T.∣ Transfer.from-fibre-stable (Fibre.Under.chart b) ∣₁)
      fibre-upper

    fibre-chart : P → FibreCalculation
    fibre-chart r = Fibre.Under.chart (fibre-upper r)

    fibre-one : (r : P) → fst (fst (fibre-chart r)) (1 , tt) ≡ Fibre.element
    fibre-one r = Fibre.Under.at-one (fibre-upper r)

    at-nine : P → Stem
    at-nine r = St.from-spectrum (fst (give r))

    marked-fibre : T.∥ StableStem ∥₁ →
      Σ[ e ∈ FibreCalculation ] fst (fst e) (1 , tt) ≡ Fibre.element
    marked-fibre q = fibre-chart (read q) , fibre-one (read q)
