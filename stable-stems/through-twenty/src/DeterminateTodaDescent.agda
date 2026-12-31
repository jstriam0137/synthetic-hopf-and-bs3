{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DeterminateTodaDescent where

-- A specified Toda class below a suspension. Only classes of the
-- three lower entries are required. The representatives and both
-- nullhomotopies may all be merely given.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import StemSeven.TorsionTransfer using (module Torsion)
open import ThreeByThree using (Period)
open import SuspensionComposition using (S; iterate; raise)
open import SpectrumDescent using (outer)
open import StableTodaLift using (double; module Raise)
import TodaImageLift
open TodaImageLift.Classes using (on-map; realize-from; zero-below)
import HigherStems.Toda as Toda
import TodaCongruence as C
open IsGroupHom

module At (a b c d : ℕ) (u : fst (π'Gr c (S d))) (v : fst (π'Gr b (S c))) (w : fst (π'Gr a (S b))) where
  G = π'Gr (suc a) (S d)
  private module Bottom = GroupStr (snd G)
  Witness = Σ[ f ∈ (S c →∙ S d) ] Σ[ g ∈ (S b →∙ S c) ] Σ[ h ∈ (S a →∙ S b) ]
    Σ[ p ∈ ∣ f ∣₂ ≡ u ] Σ[ q ∈ ∣ g ∣₂ ≡ v ] Σ[ r ∈ ∣ h ∣₂ ≡ w ] Toda.Bracket.Candidate f g h

  Unique = (f : S c →∙ S d) (g : S b →∙ S c) (h : S a →∙ S b) →
    ∣ f ∣₂ ≡ u → ∣ g ∣₂ ≡ v → ∣ h ∣₂ ≡ w → Toda.Bracket.Independent f g h

  Bounded : ℕ → Type₀
  Bounded n = (f : S c →∙ S d) (g : S b →∙ S c) (h : S a →∙ S b) →
    ∣ f ∣₂ ≡ u → ∣ g ∣₂ ≡ v → ∣ h ∣₂ ≡ w →
    (x : fst G) → Toda.Bracket.Member f g h x → Period n G x

  private
    read : Witness → fst G
    read (_ , _ , _ , _ , _ , _ , x , _) = x

    abstract
      same : Unique → (l r : Witness) → read l ≡ read r
      same t (f , g , h , p , q , r , x , m) (f′ , g′ , h′ , p′ , q′ , r′ , y , n) =
        cong fst (Toda.Bracket.candidate-is-prop f g h (t f g h p q r) (x , m)
          (y , C.At.respects f′ f g′ g h′ h (p′ ∙ sym p) (q′ ∙ sym q) (r′ ∙ sym r) y n))

  module From (k : ℕ) where
    up = outer a d k
    U = fst (iterate c d k) u
    V = fst (iterate b c k) v
    W = fst (iterate a b k) w
    Z = π'Gr (suc (k + a)) (S (k + d))

    abstract
      obtain : isInjective (iterate b d k) → isInjective (iterate a c k) →
        (F : S (k + c) →∙ S (k + d)) (H : S (k + b) →∙ S (k + c)) (J : S (k + a) →∙ S (k + b)) →
        U ≡ ∣ F ∣₂ → V ≡ ∣ H ∣₂ → W ≡ ∣ J ∣₂ →
        (z : fst Z) → Toda.Bracket.Member F H J z → T.∥ Witness ∥₁
      obtain left right F H J e j l z member = T.rec3 T.squash₁
        (λ { (f , p , p′) (g , q , q′) (h , r , r′) → T.rec T.squash₁ (λ { ((s , t) , _) →
          T.map (λ m → f , g , h , p , q , r , m)
            (Toda.Bracket.from-null-classes f g h
              (zero-below b c d k f g left (cong ∣_∣₂ (cong₂ _∘∙_ p′ q′ ∙ s)))
              (zero-below a b c k g h right (cong ∣_∣₂ (cong₂ _∘∙_ q′ r′ ∙ t)))) }) member })
        (realize-from c d k F u e) (realize-from b c k H v j) (realize-from a b k J w l)

    Identifies : fst Z → Type₀
    Identifies z = (F : S (k + c) →∙ S (k + d)) (H : S (k + b) →∙ S (k + c)) (J : S (k + a) →∙ S (k + b)) →
      ∣ F ∣₂ ≡ U → ∣ H ∣₂ ≡ V → ∣ J ∣₂ ≡ W → (y : fst Z) → Toda.Bracket.Member F H J y → y ≡ z

    abstract
      raised : (m n : ℕ) {x : fst (π'Gr m (S n))} (f : S m →∙ S n) →
        ∣ f ∣₂ ≡ x → ∣ raise m n k f ∣₂ ≡ fst (iterate m n k) x
      raised m n f p = sym (on-map m n k f) ∙ cong (fst (iterate m n k)) p

  module Chosen (t : Unique) (all : T.∥ Witness ∥₁) where
    value : fst G
    value = T.rec→Set Bottom.is-set read (same t) all

    negative = Bottom.inv value

    abstract
      computes : (witness : Witness) → value ≡ read witness
      computes l = cong (T.rec→Set Bottom.is-set read (same t)) (T.squash₁ all T.∣ l ∣₁)

      period : (n : ℕ) → Bounded n → Period n G value
      period n bound = T.rec (Bottom.is-set _ _) (λ { l@(f , g , h , p , q , r , x , m) →
        subst (Period n G) (sym (computes l)) (bound f g h p q r x m) }) all

      period-negative : (n : ℕ) → Bounded n → Period n G negative
      period-negative n bound =
        presinv (snd (Torsion.scale G (π'-comm a {A = S d}) n)) value
          ∙ cong Bottom.inv (period n bound) ∙ GroupTheory.inv1g G

    module Odd (r : ℕ) where
      k = suc (double r)
      open From k
      private module Top = GroupStr (snd Z)
      abstract
        image : (z : fst Z) → Identifies z → fst up negative ≡ z
        image z t = T.rec (Top.is-set _ _) (λ { l@(f , g , h , p , q , s , x , m) →
          cong (fst up) (cong Bottom.inv (computes l)) ∙ presinv (snd up) x ∙
          t (raise c d k f) (raise b c k g) (raise a b k h)
            (raised c d f p) (raised b c g q) (raised a b h s)
            _ (Raise.odd f g h r x m) }) all

    module Even (r : ℕ) where
      k = double r
      open From k
      private module Top = GroupStr (snd Z)
      abstract
        image : (z : fst Z) → Identifies z → fst up value ≡ z
        image z t = T.rec (Top.is-set _ _) (λ { l@(f , g , h , p , q , s , x , m) →
          cong (fst up) (computes l) ∙
          t (raise c d k f) (raise b c k g) (raise a b k h)
            (raised c d f p) (raised b c g q) (raised a b h s)
            _ (Raise.even f g h r x m) }) all
