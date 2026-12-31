{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module WhiteheadProductCell where

-- Whitehead products and extension across the two-sphere product.
-- Postcomposition is allowed by a plain function. For a simply
-- connected target the two axis homotopies need no coherence data.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Path using (Square→compPath; compPathr-cancel)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; IsoSucSphereSusp; IsoSucSphereSusp∙)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Wedge using (_⋁_; ⋁↪; _∨→_)
import Cubical.HITs.Join as J
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Whitehead using ([_∣_]; []comp≡[]; joinTo⋁;
  Iso-Susp×Susp-cofibJoinTo⋁; Susp×Susp→cofibW≡)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)

module At (n m : ℕ) {X : Pointed₀} (f : S₊∙ (2 + n) →∙ X) (g : S₊∙ (2 + m) →∙ X) where
  private
    A = S₊∙ (2 + n)
    B = S₊∙ (2 + m)
    x = pt A
    y = pt B
    W = A ⋁ B
    prod = ⋁↪ {A = A} {B = B}
    attach = joinTo⋁ {A = S₊∙ (suc n)} {B = S₊∙ (suc m)}
    chart = IsoSphereJoin (suc n) (suc m)
    split = Iso-Susp×Susp-cofibJoinTo⋁ (S₊ (suc n)) (S₊ (suc m)) (ptSn (suc n)) (ptSn (suc m))
    into = Iso.inv split
    fold : W → typ X
    fold = (f ∘∙ (Iso.inv (IsoSucSphereSusp (suc n)) , IsoSucSphereSusp∙ (suc n)))
      ∨→ (g ∘∙ (Iso.inv (IsoSucSphereSusp (suc m)) , IsoSucSphereSusp∙ (suc m)))

    abstract
      axes : (w : W) → into (P.inl w) ≡ prod w
      axes = funExt⁻ (Susp×Susp→cofibW≡ (S₊ (suc n)) (S₊ (suc m)) (ptSn (suc n)) (ptSn (suc m)))

  S = S₊ (suc (suc n + suc m))
  w : S → typ X
  w = fst [ f ∣ g ]

  private
    abstract
      formula : (a : S) → fold (attach (Iso.inv chart a)) ≡ w a
      formula a = cong (λ j → fst j a) ([]comp≡[] f g)

  module After {Y : Type₀} (u : typ X → Y) where
    Extension = Σ[ h ∈ (typ A → typ B → Y) ]
      ((a : typ A) → h a y ≡ u (fst f a)) × ((b : typ B) → h x b ≡ u (fst g b))

    opaque
      extend : (c : Y) → ((s : S) → u (w s) ≡ c) → Extension
      extend c e = (λ a b → r (Iso.fun split (a , b))) ,
        (λ a → over (P.inl a)) , (λ b → over (P.inr b))
        where
        r : P.Pushout attach (λ _ → tt) → Y
        r (P.inl v) = u (fold v)
        r (P.inr tt) = c
        r (P.push z i) = (cong (u ∘ fold ∘ attach) (sym (Iso.ret chart z))
          ∙ cong u (formula (Iso.fun chart z)) ∙ e (Iso.fun chart z)) i
        over : (v : W) → r (Iso.fun split (prod v)) ≡ u (fold v)
        over v = cong r (cong (Iso.fun split) (sym (axes v)) ∙ Iso.sec split (P.inl v))

      annihilate : isConnected 3 Y → Extension → T.∥ ((s : S) → u (w s) ≡ u (pt X)) ∥₁
      annihilate c (h , l , r) = Tr.rec T.squash₁ (λ a → T.∣ complete a ∣₁)
        (fst (isConnectedPath 1 (isConnectedPath 2 c _ _) (l x) ((cong h' glue ∙ r y) ∙ sym (cong u v))))
        where
        h' : W → Y
        h' z = h (fst (prod z)) (snd (prod z))
        glue : Path W (P.inl x) (P.inr y)
        glue = P.push tt
        v : fst f x ≡ fst g y
        v i = fold (glue i)
        a₀ : (l x ≡ (cong h' glue ∙ r y) ∙ sym (cong u v)) → h' ≡ u ∘ fold
        a₀ e = funExt λ { (P.inl a) → l a ; (P.inr b) → r b
          ; (P.push tt i) → Cubical.Foundations.Path.compPath→Square
              {p = cong h' glue} {q = cong u v} {r = l x} {s = r y}
              (sym (compPathr-cancel (cong u v) (cong h' glue ∙ r y))
                ∙ cong (_∙ cong u v) (sym e)) i }
        complete : (l x ≡ (cong h' glue ∙ r y) ∙ sym (cong u v)) → (s : S) → u (w s) ≡ u (pt X)
        complete e s = go s ∙ sym (go (ptSn (suc (suc n + suc m)))) ∙ cong u (snd [ f ∣ g ])
          where
          k : typ A × typ B → Y
          k z = h (fst z) (snd z)
          go : (s : S) → u (w s) ≡ k (into (P.inr tt))
          go b = cong u (sym (formula b)) ∙ sym (funExt⁻ (a₀ e) (attach (Iso.inv chart b)))
            ∙ cong k (sym (axes (attach (Iso.inv chart b))) ∙ cong into (P.push (Iso.inv chart b)))
