{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WhiteheadMultiple where

-- Multiplication of the right-hand entry of an attaching product.
-- Express it directly as an extension over a Cartesian product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; idEquiv)
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙; cong-∙)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (north; merid; toSusp; suspFun)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.HITs.Wedge using (_⋁∙ₗ_; ⋁↪)
open import Cubical.Homotopy.Whitehead using (joinTo⋁; Iso-Susp×Susp-cofibJoinTo⋁; Susp×Susp→cofibW≡)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ-idfun∙; πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import CellObstruction using (Null; free; pointed)
import SphereWeight
import JoinDegree as D
import LowMoore
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.Truncation as Tn
open import ThreeByThree using (Period)

private
  module Measure (n : ℕ) where
    module A' = SphereWeight.At n
    abstract
      read : (u : A'.S →∙ A'.S) (k : ℕ) → S.∣ u ∣₂ ≡ pos k ℤ[ A'.G ]· A'.gen →
        D.degree (suc n) (fst u) ≡ pos k
      read u k p = D.pointed n u ∙ A'.coordinate A'.coord (πₙ'Sⁿ≅ℤ-idfun∙ n) S.∣ u ∣₂ (pos k) p

      write : (u : A'.S →∙ A'.S) (k : ℕ) → D.degree (suc n) (fst u) ≡ pos k →
        S.∣ u ∣₂ ≡ pos k ℤ[ A'.G ]· A'.gen
      write u k p = let m = πₙ'Sⁿ-gen-by-idfun n S.∣ u ∣₂ in
        snd m ∙ cong (λ j → j ℤ[ A'.G ]· A'.gen)
          (sym (D.pointed n u ∙ A'.coordinate A'.coord (πₙ'Sⁿ≅ℤ-idfun∙ n) S.∣ u ∣₂ (fst m) (snd m)) ∙ p)
  abstract
    via-sphere : {A : Type₀} (n : ℕ) (s : Iso A (S₊ n)) (f : A → A) →
      D.degree n (Iso.fun s ∘ f ∘ Iso.inv s) ≡ D.via (isoToEquiv s) f
    via-sphere n s f = refl

    via-id : (n : ℕ) (f : S₊ n → S₊ n) →
      D.via (idEquiv (S₊ n)) f ≡ D.degree n f
    via-id n f = refl

module Over (l b : ℕ) where
  m = suc l
  r = m + (suc b)
  private module Z = SphereWeight.At r
  A = S₊∙ m
  B = S₊∙ (suc b)
  W = S₊∙ (suc m) ⋁∙ₗ S₊∙ (suc (suc b))
  prod = ⋁↪ {A = S₊∙ (suc m)} {B = S₊∙ (suc (suc b))}
  sphere = IsoSphereJoin m (suc b)
  attach = joinTo⋁ {A = A} {B = B}
  toProd = Iso.inv (Iso-Susp×Susp-cofibJoinTo⋁ (S₊ m) (S₊ (suc b)) (ptSn m) (ptSn (suc b)))
  abstract
    attach-null : (x : Jn.join (S₊ m) (S₊ (suc b))) → prod (attach x) ≡ toProd (P.inr tt)
    attach-null x = sym (funExt⁻ (Susp×Susp→cofibW≡ (S₊ m) (S₊ (suc b)) (ptSn m) (ptSn (suc b))) (attach x))
      ∙ cong toProd (P.push x)

    scale : {Y : Pointed₀} (n k : ℕ) (u : S₊∙ (suc n) →∙ Y)
      (d : S₊∙ (suc n) →∙ S₊∙ (suc n))
      → S.∣ d ∣₂ ≡ pos k ℤ[ π'Gr n (S₊∙ (suc n)) ]· S.∣ idfun∙ (S₊∙ (suc n)) ∣₂
      → S.∣ u ∘∙ d ∣₂ ≡ pos k ℤ[ π'Gr n Y ]· S.∣ u ∣₂
    scale {Y} n k u d mark = cong (fst (π'∘∙Hom n u)) mark
      ∙ homPresℤ· (π'∘∙Hom n u) S.∣ idfun∙ _ ∣₂ (pos k)
      ∙ cong (pos k ℤ[ π'Gr n Y ]·_) (cong S.∣_∣₂ (∘∙-idˡ u))

  module Multiple (k : ℕ) where
    module L = LowMoore.Space b k
    g = L.degree
    j = Jn.join→ (idfun (S₊ m)) (fst g)
    d : S₊∙ (suc r) →∙ S₊∙ (suc r)
    d = Iso.fun sphere ∘ j ∘ Iso.inv sphere , refl
    act : typ W → typ W
    act (P.inl x) = P.inl x
    act (P.inr y) = P.inr (suspFun (fst g) y)
    act (P.push tt i) = P.push tt i

    abstract
      natural : (t : Jn.join (S₊ m) (S₊ (suc b))) → act (attach t) ≡ attach (j t)
      natural (Jn.inl x) = refl
      natural (Jn.inr y) = refl
      natural (Jn.push x y i) l = path l i
        where
        law : cong (suspFun (fst g)) (toSusp B y) ≡ toSusp B (fst g y)
        law = cong-∙ (suspFun (fst g)) (merid y) (sym (merid (pt B)))
          ∙ cong (λ z → merid (fst g y) ∙ sym (merid z)) (snd g)
        hook : Path (S₊ (suc (suc b))) north north → Path (typ W) (P.inr north) (P.inl north)
        hook q = (λ i → P.inr (q i)) ∙∙ sym (P.push tt) ∙∙ (λ i → P.inl (toSusp A x i))
        path : cong (act ∘ attach) (Jn.push x y) ≡ cong (attach ∘ j) (Jn.push x y)
        path = cong-∙∙ act (λ i → P.inr (toSusp B y i)) (sym (P.push tt)) (λ i → P.inl (toSusp A x i))
          ∙ cong hook law

      marked : S.∣ d ∣₂ ≡ pos k ℤ[ Z.G ]· Z.gen
      marked = Measure.write r d k
        (via-sphere (suc r) sphere j
        ∙ subst (λ u → (z : Jn.join (S₊ m) (S₊ (suc b)) ≃ S₊ (suc u)) →
               D.via z j ≡ D.via (idEquiv (S₊ (suc b))) (fst g)) (sym (+-suc m b))
            (λ z → D.right m b (idEquiv (S₊ m)) (idEquiv (S₊ (suc b))) z (fst g)) (isoToEquiv sphere)
        ∙ via-id (suc b) (fst g) ∙ Measure.read b g k L.mark)

    e : S₊∙ (suc (suc b)) →∙ S₊∙ (suc (suc b))
    e = suspFun (fst g) , refl

    module For {F : Pointed₀} (h : W →∙ F) where
      private
        X = S₊∙ (suc m)
        Y = S₊∙ (suc (suc b))
        whole = fst h ∘ act
        ax : (S₊∙ (suc r) →∙ W)
        ax = (attach , sym (P.push tt)) ∘∙
          ((Iso.inv sphere , refl) ∘∙ idfun∙ (S₊∙ (suc r)))
        toCell = Iso.fun (Iso-Susp×Susp-cofibJoinTo⋁ (S₊ m) (S₊ (suc b)) (ptSn m) (ptSn (suc b)))

      p = h ∘∙ ax
      Extends = T.∥ Σ[ m' ∈ (typ X → typ Y → typ F) ]
        ((x : typ X) → m' x (pt Y) ≡ fst h (P.inl x)) ×
        ((y : typ Y) → m' (pt X) y ≡ fst h (P.inr (fst e y))) ∥₁
      Small = Period k (π'Gr r F) S.∣ p ∣₂

      private
        abstract
          compare : (x : Jn.join (typ A) (typ B)) →
            fst p (fst d (Iso.fun sphere x)) ≡ whole (attach x)
          compare x = cong (fst p ∘ Iso.fun sphere ∘ j) (Iso.ret sphere x)
            ∙ cong (fst h) (cong attach (Iso.ret sphere (j x)) ∙ sym (natural x))

          convert : Small → Null (whole ∘ attach)
          convert t = T.map (λ { (v , q) → v , funExt (λ x →
            sym (compare x) ∙ funExt⁻ q (Iso.fun sphere x)) })
            (free (p ∘∙ d) (scale r k p d marked ∙ t))

          glue : isConnected 3 (typ F) → Extends →
            T.∥ Σ[ w ∈ (typ X × typ Y → typ F) ] whole ≡ w ∘ prod ∥₁
          glue c = T.rec T.squash₁ λ { (w , l' , r') →
            Tn.rec T.squash₁ (λ a → T.∣ (λ t → w (fst t) (snd t)) ,
              sym (funExt (λ { (P.inl x) → l' x
                             ; (P.inr y) → r' y
                             ; (P.push tt i) → a i })) ∣₁)
              (fst (isConnectedPathP 1 {A = λ i → w (pt X) (pt Y) ≡ whole (P.push tt i)}
                (isConnectedPath 2 c _ _) (l' (pt X)) (r' (pt Y)))) }

      abstract
        extend : Small → Extends
        extend t = T.map (λ { (v , q) → run v q }) (convert t)
          where
          run : (v : typ F) → whole ∘ attach ≡ (λ _ → v) →
            Σ[ m' ∈ (typ X → typ Y → typ F) ]
            ((x : typ X) → m' x (pt Y) ≡ fst h (P.inl x)) ×
            ((y : typ Y) → m' (pt X) y ≡ fst h (P.inr (fst e y)))
          run v q = (λ x y → h' (toCell (x , y))) , (λ x → same (P.inl x)) , (λ y → same (P.inr y))
            where
            h' : P.Pushout attach (λ _ → tt) → typ F
            h' (P.inl x) = whole x
            h' (P.inr tt) = v
            h' (P.push z j) = q j z
            same : (x : typ W) → h' (toCell (prod x)) ≡ whole x
            same x = cong h' (cong toCell
              (sym (funExt⁻ (Susp×Susp→cofibW≡ (S₊ m) (S₊ (suc b)) (ptSn m) (ptSn (suc b))) x))
              ∙ Iso.sec (Iso-Susp×Susp-cofibJoinTo⋁ (S₊ m) (S₊ (suc b)) (ptSn m) (ptSn (suc b))) (P.inl x))

        read : isConnected 3 (typ F) → Extends → Small
        read c t = sym (scale r k p d marked) ∙ pointed (p ∘∙ d) (T.map (λ { (w , q) →
          w (toProd (P.inr tt)) , funExt (λ x →
            let z = Iso.inv sphere x
            in cong (fst p ∘ fst d) (sym (Iso.sec sphere x))
              ∙ compare z ∙ funExt⁻ q (attach z) ∙ cong w (attach-null z)) }) (glue c t))

module At (l : ℕ) = Over l 8
