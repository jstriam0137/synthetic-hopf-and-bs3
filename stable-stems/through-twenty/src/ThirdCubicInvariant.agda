{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCubicInvariant where

-- Normalize H₃ on ΩS³ by lifting the external product on a triple
-- smash. Prefix differentiation checks its integral coefficient.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToPath)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Int.Properties using (isSetℤ)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.James.Base as J
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr; isConnectedSubtr')
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.ZCohomology.Properties using (isHomogeneousKn; isConnectedKn)
open import DividedCoordinates renaming (cup to unit-cup)
open import StemSeven.WordCoordinates using (encode)
open import JamesThreeLetterProduct using (Three; word₃)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.Homotopy.Loopspace using (Ω)
open import SevenRestriction using (module Domain)
module Target = Domain
private
  module Detect where
    private
      Words = J.James (S₊∙ 2)
      connected : isConnected 2 Words
      connected = subst (isConnected 2) (isoToPath (equivToIso encode))
        (isConnectedSubtr 2 1 (isConnectedPath 3 (sphereConnected 3) _ _))

      X = S₊∙ 2
      module Read (n : ℕ) (gysin : coHomK n ≃ (X →∙ coHomK-ptd (2 + n))) where
        Y = coHomK-ptd (2 + n)
        R : typ Y → Type₀
        R y = X →∙ (typ Y , y)
        slide : (y : typ Y) → R y ≃ coHomK n
        slide y = compEquiv (pathToEquiv (cong (X →∙_) (sym (isHomogeneousKn (2 + n) y))))
          (invEquiv gysin)

        prefix : (f : Words → typ Y) (w : Words) → R (f w)
        prefix f w = (λ x → f (x J.∷ w)) , sym (cong f (J.unit w))

        derive : (Words → typ Y) → Words → coHomK n
        derive f w = fst (slide (f w)) (prefix f w)

        same : (f g : Words → typ Y) (w : Words) →
          ((x : S₊ 2) → f (x J.∷ w) ≡ g (x J.∷ w)) → derive f w ≡ derive g w
        same f g w p = sym (forget (f w) (prefix f w)) ∙ cong read (funExt p)
          ∙ forget (g w) (prefix g w)
          where
          read : (S₊ 2 → typ Y) → coHomK n
          read u = fst (slide (u (pt X))) (u , refl)
          forget : (y : typ Y) (u : R y) → read (fst u) ≡ fst (slide y) u
          forget y (u , q) i = fst (slide (q i)) (u , λ j → q (i ∧ j))

        module Recover (f g : Words → typ Y) (q : derive f ≡ derive g) where
          step : (w : Words) (p : f w ≡ g w) → PathP (λ i → R (p i)) (prefix f w) (prefix g w)
          step w p i = hcomp (λ j → λ
            { (i = i0) → retEq (slide (f w)) (prefix f w) j
            ; (i = i1) → retEq (slide (g w)) (prefix g w) j })
            (invEq (slide (p i)) (q i w))

          go : f J.[] ≡ g J.[] → (w : Words) → f w ≡ g w
          go e J.[] = e
          go e (x J.∷ w) i = fst (step w (go e w) i) x
          go e (J.unit w j) i = snd (step w (go e w) i) (~ j)

        injective : (f g : Words → typ Y) →
          S.∣ derive f ∣₂ ≡ S.∣ derive g ∣₂ → S.∣ f ∣₂ ≡ S.∣ g ∣₂
        injective f g e = T.rec (S.squash₂ _ _) (λ q → Tr.rec (S.squash₂ _ _)
          (λ p → cong S.∣_∣₂ (funExt (Recover.go f g q p)))
          (fst (isConnectedPath 1 (isConnectedSubtr' (1 + n) 2 (isConnectedKn (1 + n))) (f J.[]) (g J.[]))))
          (Iso.fun S.PathIdTrunc₀Iso e)

      abstract
        c₀ : coHomK 0 ≃ (X →∙ coHomK-ptd 2)
        c₀ = fst (unit-cup 2 0)
        c₂ : coHomK 2 ≃ (X →∙ coHomK-ptd 4)
        c₂ = fst (unit-cup 2 2)
        c₄ : coHomK 4 ≃ (X →∙ coHomK-ptd 6)
        c₄ = fst (unit-cup 2 4)
      module Third = Read 4 c₄ using (derive; injective; same)
      module First = Read 0 c₀ using (derive; injective; same)
      module Second = Read 2 c₂ using (derive; injective; same)

      one : (f g : Words → coHomK 2) → ((x : S₊ 2) → f (x J.∷ J.[]) ≡ g (x J.∷ J.[])) →
        S.∣ f ∣₂ ≡ S.∣ g ∣₂
      one f g q = First.injective f g (cong S.∣_∣₂
        (funExt λ w → sym (at f w) ∙ First.same f g J.[] q ∙ at g w))
        where
        at : (a : Words → coHomK 2) (w : Words) → First.derive a J.[] ≡ First.derive a w
        at a w = cong (Tr.rec isSetℤ (First.derive a))
          (isContr→isProp connected Tr.∣ J.[] ∣ₕ Tr.∣ w ∣ₕ)

    abstract
      two : (f g : Words → coHomK 4) →
        ((x y : S₊ 2) → f (x J.∷ y J.∷ J.[]) ≡ g (x J.∷ y J.∷ J.[])) →
        S.∣ f ∣₂ ≡ S.∣ g ∣₂
      two f g q = Second.injective f g (one (Second.derive f) (Second.derive g)
        (λ y → Second.same f g (y J.∷ J.[]) (λ x → q x y)))

      three : (f g : Words → coHomK 6) →
        S.∣ f ∘ word₃ ∣₂ ≡ S.∣ g ∘ word₃ ∣₂ → S.∣ f ∣₂ ≡ S.∣ g ∣₂
      three f g q = T.rec (S.squash₂ _ _) (λ p → Third.injective f g
        (two (Third.derive f) (Third.derive g)
          (λ y z → Third.same f g (y J.∷ z J.∷ J.[]) (λ x → funExt⁻ p (x , y , z)))))
        (Iso.fun S.PathIdTrunc₀Iso q)

private
  module Smash where
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (fiber; equivToIso; invEquiv; idEquiv)
    open import Cubical.Foundations.Isomorphism using (Iso; compIso; isoToEquiv)
    open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
    open import Cubical.HITs.Sn.Multiplication using (SphereSmashIso)
    open import Cubical.HITs.Susp using (toSusp)
    open import Cubical.HITs.SmashProduct using (_⋀∙_; _⋀→∙_; ⋀≃; SmashAdjIso)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
    open import Cubical.ZCohomology.Base using (coHomK-ptd)
    open import Cubical.ZCohomology.RingStructure.CupProduct using (⌣ₖ∙∙; _⌣ₖ_)
    import PointedSectionClass
    open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
    open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension; along-equiv; sphere)
    Atom = S₊ 2
    u : Atom → coHomK 2
    u = Tr.∣_∣ₕ
    open Target using (letter)

    X = S₊∙ 2
    Y = S₊∙ 7
    Triple = X ⋀∙ (X ⋀∙ X)
    letters : Atom → Atom → Atom → typ Triple
    letters x y z = P.inr (x , P.inr (y , z))

    private
      chart : Iso (typ Triple) (S₊ 6)
      chart = compIso (equivToIso (⋀≃ (idEquiv _ , refl)
        (isoToEquiv (SphereSmashIso 2 2) , refl))) (SphereSmashIso 2 4)

      atom : X →∙ coHomK-ptd 2
      atom = u , refl

      pair : (X ⋀∙ X) →∙ coHomK-ptd 4
      pair = Iso.inv SmashAdjIso (⌣ₖ∙∙ 2 2) ∘∙ (atom ⋀→∙ atom)
      cup : Triple →∙ coHomK-ptd 6
      cup = Iso.inv SmashAdjIso (⌣ₖ∙∙ 2 4) ∘∙ (atom ⋀→∙ pair)

    module Orientation {D : Pointed₀} (d : ℕ) (e : Iso (typ D) (S₊ (2 + d)))
      (z : D →∙ coHomK-ptd (2 + d)) (u : typ (Ω (S₊∙ (3 + d))) → coHomK (2 + d))
      (rule : (x : S₊ (2 + d)) → u (toSusp (S₊∙ (2 + d)) x) ≡ Tr.∣ x ∣ₕ) where
      private
        V = Ω (S₊∙ (3 + d))
        Fibre : typ D → Type₀
        Fibre w = fiber (Tr.∣_∣ₕ {A = S₊ (2 + d)} {n = 4 + d}) (fst z w)

        abstract
          dimension : Dimension ℓ-zero (2 + d) (typ D)
          dimension = along-equiv (invEquiv (isoToEquiv e)) (sphere (2 + d))
        Section = (w : typ D) → Fibre w
        lifted : Section → typ D → typ V
        lifted v w = toSusp (S₊∙ (2 + d)) (fst (v w))
        Point : Section → Type₀
        Point v = lifted v (pt D) ≡ pt V
        pointing : (v : Section) → isConnected 2 (Point v)
        pointing v = isConnectedSubtr' d 2
          (isConnectedPath (2 + d) (isConnectedPath (3 + d) (sphereConnected (3 + d)) _ _) _ _)
        module Class = PointedSectionClass.At dimension Fibre
          (λ w → truncation-unit-connected (4 + d) (fst z w)) Point pointing using (chosen)

      abstract
        orientation : S.∥ Σ[ h ∈ D →∙ V ] ((w : typ D) → u (fst h w) ≡ fst z w) ∥₂
        orientation = S.map (λ { (v , p) → (lifted v , p) , (λ w → rule _ ∙ snd (v w)) })
          Class.chosen

    module Three = Orientation 4 chart cup Target.u letter using (orientation)
    import LoopSphereClasses
    open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
    open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
    module Fourth = LoopSphereClasses.At 2
      (isConnectedFunSubtr 6 2 _ (isConnectedσ 3 {A = S₊∙ 4} (sphereConnected 4))) using (letter; u)
    module Two = Orientation 2 (SphereSmashIso 2 2) pair Fourth.u Fourth.letter

    Agreement : (Triple →∙ Ω Y) → Type₀
    Agreement h = (x y z : Atom) → Target.u (fst h (letters x y z)) ≡ (u x ⌣ₖ (u y ⌣ₖ u z))

    abstract
      choice : S.∥ Σ[ h ∈ (Triple →∙ Ω Y) ] Agreement h ∥₂
      choice = S.map (λ { (h , p) → h , λ x y z → p (letters x y z) }) Three.orientation
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; rUnitₖ)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import JamesThreeLetterProduct using (quadratic; cubic)
open Smash using (Atom; u)
import OrderedJamesTriples

private
  open Smash using (X; Y; Triple)
  abstract
    one : (z : Atom) → quadratic (z J.∷ J.[]) ≡ 0ₖ 4
    one z = rUnitₖ 4 _ ∙ ⌣ₖ-0ₖ 2 2 (u z)

    two : (y z : Atom) → quadratic (y J.∷ z J.∷ J.[]) ≡ u y ⌣ₖ u z
    two y z = cong₂ _+ₖ_ (cong (u y ⌣ₖ_) (rUnitₖ 2 (u z))) (one z) ∙ rUnitₖ 4 _

    vanish : (y z : Atom) → cubic (y J.∷ z J.∷ J.[]) ≡ 0ₖ 6
    vanish y z = cong₂ _+ₖ_ (cong (u y ⌣ₖ_) (one z) ∙ ⌣ₖ-0ₖ 2 4 (u y))
      (rUnitₖ 6 _ ∙ ⌣ₖ-0ₖ 2 4 (u z)) ∙ rUnitₖ 6 _

    evaluate : (x y z : Atom) → cubic (x J.∷ y J.∷ z J.∷ J.[]) ≡ (u x ⌣ₖ (u y ⌣ₖ u z))
    evaluate x y z = cong₂ _+ₖ_ (cong (u x ⌣ₖ_) (two y z)) (vanish y z) ∙ rUnitₖ 6 _

James = Ω (S₊∙ 3) →∙ Ω (S₊∙ 7)
Agreement : James → Type₀
Agreement h = ST.∣ Target.u ∘ fst h ∣₂ ≡ ST.∣ cubic ∘ fst encode ∣₂

private
  module From (h : Triple →∙ Ω Y) (p : Smash.Agreement h) where
    module Read = OrderedJamesTriples.On X Y h using (three; triples)

    f : James
    f = Read.triples ∘ fst encode , refl

    abstract
      coefficient : (x y z : Atom) → Target.u (Read.triples (x J.∷ y J.∷ z J.∷ J.[]))
        ≡ cubic (x J.∷ y J.∷ z J.∷ J.[])
      coefficient x y z = cong Target.u (Read.three x y z) ∙ p x y z ∙ sym (evaluate x y z)

      class : ST.∣ Target.u ∘ Read.triples ∣₂ ≡ ST.∣ cubic ∣₂
      class = Detect.three (Target.u ∘ Read.triples) cubic
        (cong ST.∣_∣₂ (funExt λ { (x , y , z) → coefficient x y z }))

      witness : Agreement f
      witness = cong (ST.map (_∘ fst encode)) class

abstract
  chosen : ST.∥ Σ[ h ∈ James ] Agreement h ∥₂
  chosen = ST.map (λ { (h , p) → From.f h p , From.witness h p }) Smash.choice

  exists : T.∥ Σ[ h ∈ James ] Agreement h ∥₁
  exists = ST.rec (isProp→isSet T.squash₁) T.∣_∣₁ chosen

import OrderedJamesPairs
import Cubical.HITs.Pushout as P
open import Cubical.HITs.SmashProduct using (_⋀∙_)
module Fourth = Smash.Fourth

Pairs = Ω (S₊∙ 3) →∙ Ω (S₊∙ 5)
Normalized : Pairs → Type₀
Normalized h = ST.∣ Fourth.u ∘ fst h ∣₂ ≡ ST.∣ quadratic ∘ fst encode ∣₂

private
  module Pair (h : (X ⋀∙ X) →∙ Ω (S₊∙ 5))
    (p : (x y : Atom) → Fourth.u (fst h (P.inr (x , y))) ≡ (u x ⌣ₖ u y)) where
    module V = OrderedJamesPairs.Pairs X (S₊∙ 5) (λ x y → fst h (P.inr (x , y)))
      (λ x → cong (fst h) (sym (P.push (P.inl x))) ∙ snd h)
      (λ y → cong (fst h) (sym (P.push (P.inr y))) ∙ snd h) using (all-pairs; two-law)

    f : Pairs
    f = V.all-pairs ∘ fst encode , refl

    abstract
      witness : Normalized f
      witness = cong (ST.map (_∘ fst encode)) (Detect.two (Fourth.u ∘ V.all-pairs) quadratic
        (λ x y → cong Fourth.u (V.two-law x y) ∙ p x y ∙ sym (two x y)))

abstract
  chosenPairs : ST.∥ Σ[ h ∈ Pairs ] Normalized h ∥₂
  chosenPairs = ST.map (λ { (h , p) → let b = λ x y → p (P.inr (x , y))
    in Pair.f h b , Pair.witness h b }) Smash.Two.orientation

  pairs : T.∥ Σ[ h ∈ Pairs ] Normalized h ∥₁
  pairs = ST.rec (isProp→isSet T.squash₁) T.∣_∣₁ chosenPairs
