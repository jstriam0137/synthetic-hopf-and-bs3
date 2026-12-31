{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesJoinReadout where

-- A self-join can be read by a homomorphism in the sphere-valued
-- homotopy group. No orientation for the join equivalence is needed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T

private module WordCorrection where
  -- For a sphere with multiplication, the product of two letters
  -- differs from a single letter by a map from the smash. The new
  -- mixed term has dimension 3n and hence vanishes on Sⁿ × Sⁿ.
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.GroupoidLaws
  open import Cubical.Foundations.Path using (compPathr-cancel)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn.Multiplication using (SphereSmashIso; _⌣S_)
  open import Cubical.HITs.SmashProduct using (_⋀_)
  import Cubical.HITs.Pushout as P
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
  open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension; sphere)
  open import SyntheticGeometry.Cellular.DimensionFibrations using (sigma-dimension)

  module Axes (A B Z : Pointed₀) (f : typ A → typ B → typ Z)
      (l : (x : typ A) → f x (pt B) ≡ pt Z) (r : (y : typ B) → f (pt A) y ≡ pt Z) where
    private
      r′ : (y : typ B) → pt Z ≡ f (pt A) y
      r′ y = sym (l (pt A)) ∙ r (pt B) ∙ sym (r y)

      corner : sym (l (pt A)) ≡ r′ (pt B)
      corner = rUnit _ ∙ cong (sym (l (pt A)) ∙_) (sym (rCancel (r (pt B))))

    factor : A ⋀ B → typ Z
    factor (P.inl tt) = pt Z
    factor (P.inr (x , y)) = f x y
    factor (P.push (P.inl x) i) = l x (~ i)
    factor (P.push (P.inr y) i) = r′ y i
    factor (P.push (P.push tt j) i) = corner j i

  module On (k : ℕ) {D Z : Pointed₀} where
    private
      n = suc k
      m = n + n
      A = S₊∙ n
      B = S₊∙ m
      e = SphereSmashIso n n
      g = SphereSmashIso m n
      dim : Dimension ℓ-zero m (typ A × typ A)
      dim = sigma-dimension n n (sphere n) (λ _ → sphere n)

      high = S₊∙ (m + n)
      base = pt high

      abstract
        contract : (u : typ A × typ A → typ high) → T.∥ ((t : typ A × typ A) → u t ≡ base) ∥₁
        contract u = dim (λ t → u t ≡ base) (λ t → isConnectedPath (suc m)
          (isConnectedSubtr (suc (suc m)) k (subst (λ d → Cubical.Homotopy.Connected.isConnected d (typ high))
            (cong suc (+-comm m n) ∙ cong (λ j → suc (suc j)) (+-comm k m) ∙ +-comm (suc (suc m)) k) (sphereConnected (m + n)))) _ _)

    module With (mult : typ A → typ A → typ A)
      (L : (x : typ A) → mult (pt A) x ≡ x) (R : (x : typ A) → mult x (pt A) ≡ x)
      (s : A →∙ Ω D) (f : typ (Ω D) → typ Z)
      (single : (x : typ A) → f (fst s x) ≡ pt Z) where

      private
        u = fst s
        product : typ A → typ A → typ (Ω D)
        product x y = u x ∙ u y
        error : typ A → typ A → typ (Ω D)
        error x y = product x y ∙ sym (u (mult x y))

        l : (x : typ A) → error x (pt A) ≡ refl
        l x = cong₂ _∙_ (cong (u x ∙_) (snd s) ∙ sym (rUnit _)) (cong (sym ∘ u) (R x)) ∙ rCancel (u x)
        r : (x : typ A) → error (pt A) x ≡ refl
        r x = cong₂ _∙_ (cong (_∙ u x) (snd s) ∙ sym (lUnit _)) (cong (sym ∘ u) (L x)) ∙ rCancel (u x)

        module E = Axes A A (Ω D) error l r

      correction : B →∙ Ω D
      fst correction x = E.factor (Iso.inv e x)
      snd correction = cong E.factor (Iso.ret e (P.inl tt))

      private
        mixed : typ B → typ A → typ Z
        mixed z x = f (fst correction z ∙ u x)
        left : (z : typ B) → f (fst correction z) ≡ pt Z → mixed z (pt A) ≡ pt Z
        left z p = cong f (cong (fst correction z ∙_) (snd s) ∙ sym (rUnit _)) ∙ p
        right : (x : typ A) → mixed (pt B) x ≡ pt Z
        right x = cong f (cong (_∙ u x) (snd correction) ∙ sym (lUnit _)) ∙ single x
        arg : typ A × typ A → typ high
        arg (x , y) = (x ⌣S y) ⌣S mult x y

      module Killed (zero : (z : typ B) → f (fst correction z) ≡ pt Z) where
        private
          module M = Axes B A Z mixed (λ z → left z (zero z)) right
          apply : ((t : typ A × typ A) → arg t ≡ base) →
            (x y : typ A) → f (product x y) ≡ pt Z
          apply p x y = cong f (sym (compPathr-cancel (u (mult x y)) (product x y))
            ∙ cong (_∙ u (mult x y)) (sym (cong E.factor (Iso.ret e (P.inr (x , y))))))
            ∙ cong M.factor (sym (Iso.ret g (P.inr (x ⌣S y , mult x y)))
              ∙ cong (Iso.inv g) (p (x , y)) ∙ Iso.ret g (P.inl tt))

        abstract
          vanishes : T.∥ ((x y : typ A) → f (product x y) ≡ pt Z) ∥₁
          vanishes = T.map apply (contract arg)

open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed; suspFun∙)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
import Cubical.HITs.Join as J
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω; Ω≃∙)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; π'Iso; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import SevenFibreHopf using (module Adj)

import JamesJoinDetector
open IsGroupHom

private
  module A = Adj (S₊∙ 7) 13
  module B = Adj (S₊∙ 4) 13
  module C = Adj (S₊∙ 8) 13
  module J₄ = JamesJoinDetector.For (S₊∙ 4) (isConnectedSubtr 2 3 (sphereConnected 4))
  e = π'Iso 13 (Ω≃∙ (joinSphereEquiv∙ 4 4))
  d = compGroupHom B.down (π'∘∙Hom 13 J₄.read)

detect = compGroupHom d (compGroupHom (GroupEquiv→GroupHom e) C.up)

module At (q : S₊∙ 7 →∙ S₊∙ 4)
    (m : S₊ 7 → S₊ 7 → S₊ 7)
    (l : (x : S₊ 7) → m (ptSn 7) x ≡ x)
    (r : (x : S₊ 7) → m x (ptSn 7) ≡ x) where
  private
    module Jq = J₄.Pull q
    module W = WordCorrection.On.With 6 {D = S₊∙ 8} {Z = Ω J₄.Y}
      m l r (toSuspPointed (S₊∙ 7)) Jq.test Jq.single
    f = W.correction
    loop : S₊∙ 14 →∙ Ω (S₊∙ 5)
    loop = (λ x → cong (fst (suspFun∙ (fst q))) (fst f x)) , cong (cong (fst (suspFun∙ (fst q)))) (snd f)
    value = ∣ J₄.read ∘∙ loop ∣₂

  witness : S₊∙ 15 →∙ S₊∙ 8
  witness = botᵣ {A = S₊∙ 7} 14 f
  x = ∣ suspFun∙ (fst q) ∘∙ witness ∣₂

  private
    abstract
      natural : x ≡ fst B.up ∣ loop ∣₂
      natural = cong ∣_∣₂ (Cubical.Data.Sigma.ΣPathP
        (funExt (λ { north → refl ; south → refl ; (merid a i) → refl }) , sym (Cubical.Foundations.GroupoidLaws.rUnit refl)))
        where
        import Cubical.Data.Sigma
        import Cubical.Foundations.GroupoidLaws

      project : fst d x ≡ value
      project = cong (fst (π'∘∙Hom 13 J₄.read))
        (cong (fst B.down) natural ∙ Iso.ret (fst B.adj) ∣ loop ∣₂)

      read : isInKer detect x → value ≡ 1π' 14
      read p = sym project ∙ sym (retEq (fst e) (fst d x))
        ∙ cong (invEq (fst e)) (sym (Iso.ret (fst C.adj) (fst (fst e) (fst d x)))
          ∙ cong (fst C.down) p ∙ pres1 (snd C.down) ∙ sym (pres1 (snd e)))
        ∙ retEq (fst e) (1π' 14)

  abstract
    null : isInKer detect x →
      T.∥ ((z : J.join (S₊ 7) (S₊ 7)) → pt J₄.Y ≡ J.join→ (fst q) (fst q) z) ∥₁
    null p = T.rec T.squash₁ (λ a → T.map Jq.Vanishes.null
      (W.Killed.vanishes (λ z i → fst (a i) z)))
      (Iso.fun (ST.PathIdTrunc₀Iso {a = J₄.read ∘∙ loop}) (read p))
