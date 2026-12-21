{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CrossProductExtension where

-- The degree calculation of FibreCrossExponent, separated from
-- the null-projection hypothesis so any product extension suffices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber; idEquiv)
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙; cong-∙)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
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
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ-idfun∙; πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import CellObstruction using (Null; free; pointed)
import SphereWeight
import JoinDegree as D
import LowMoore
import Cubical.HITs.Truncation as Tr
open import Cubical.Data.Sigma using (_×_)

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

  module X = SphereWeight.At 8
  module Z = SphereWeight.At 15
  A = S₊∙ 6
  B = S₊∙ 9
  W = S₊∙ 7 ⋁∙ₗ S₊∙ 10
  prod = ⋁↪ {A = S₊∙ 7} {B = S₊∙ 10}
  sphere = IsoSphereJoin 6 9
  attach = joinTo⋁ {A = A} {B = B}
  toProd = Iso.inv (Iso-Susp×Susp-cofibJoinTo⋁ (S₊ 6) (S₊ 9) (ptSn 6) (ptSn 9))
  abstract
    attach-null : (x : Jn.join (S₊ 6) (S₊ 9)) → prod (attach x) ≡ toProd (P.inr tt)
    attach-null x = sym (funExt⁻ (Susp×Susp→cofibW≡ (S₊ 6) (S₊ 9) (ptSn 6) (ptSn 9)) (attach x))
      ∙ cong toProd (P.push x)

    scale : {Y : Pointed₀} (n k : ℕ) (u : S₊∙ (suc n) →∙ Y)
      (d : S₊∙ (suc n) →∙ S₊∙ (suc n))
      → S.∣ d ∣₂ ≡ pos k ℤ[ π'Gr n (S₊∙ (suc n)) ]· S.∣ idfun∙ (S₊∙ (suc n)) ∣₂
      → S.∣ u ∘∙ d ∣₂ ≡ pos k ℤ[ π'Gr n Y ]· S.∣ u ∣₂
    scale {Y} n k u d mark = cong (fst (π'∘∙Hom n u)) mark
      ∙ homPresℤ· (π'∘∙Hom n u) S.∣ idfun∙ _ ∣₂ (pos k)
      ∙ cong (pos k ℤ[ π'Gr n Y ]·_) (cong S.∣_∣₂ (∘∙-idˡ u))

  module Multiple (k : ℕ) where
    module L = LowMoore.Space 8 k
    g = L.degree
    j = Jn.join→ (idfun (S₊ 6)) (fst g)
    d : S₊∙ 16 →∙ S₊∙ 16
    d = Iso.fun sphere ∘ j ∘ Iso.inv sphere , refl
    act : typ W → typ W
    act (P.inl x) = P.inl x
    act (P.inr y) = P.inr (suspFun (fst g) y)
    act (P.push tt i) = P.push tt i

    abstract
      natural : (t : Jn.join (S₊ 6) (S₊ 9)) → act (attach t) ≡ attach (j t)
      natural (Jn.inl x) = refl
      natural (Jn.inr y) = refl
      natural (Jn.push x y i) l = path l i
        where
        law : cong (suspFun (fst g)) (toSusp B y) ≡ toSusp B (fst g y)
        law = cong-∙ (suspFun (fst g)) (merid y) (sym (merid (pt B)))
          ∙ cong (λ z → merid (fst g y) ∙ sym (merid z)) (snd g)
        hook : Path (S₊ 10) north north → Path (typ W) (P.inr north) (P.inl north)
        hook q = (λ i → P.inr (q i)) ∙∙ sym (P.push tt) ∙∙ (λ i → P.inl (toSusp A x i))
        path : cong (act ∘ attach) (Jn.push x y) ≡ cong (attach ∘ j) (Jn.push x y)
        path = cong-∙∙ act (λ i → P.inr (toSusp B y i)) (sym (P.push tt)) (λ i → P.inl (toSusp A x i))
          ∙ cong hook law

      marked : S.∣ d ∣₂ ≡ pos k ℤ[ Z.G ]· Z.gen
      marked = Measure.write 15 d k
        (via-sphere 16 sphere j ∙ D.right 6 8 (idEquiv (S₊ 6)) (idEquiv (S₊ 9)) (isoToEquiv sphere) (fst g)
        ∙ via-id 9 (fst g) ∙ Measure.read 8 g k L.mark)

module Test (F : Pointed₀) (connected : isConnected 3 (typ F))
    (k : ℕ) (h : W →∙ F) where
  private
    open Multiple k
    b = fst h ∘ act
    Extends = T.∥ Σ[ m ∈ (S₊ 7 × S₊ 10 → typ F) ] b ≡ m ∘ prod ∥₁
    abstract
      glue : (m : S₊ 10 → S₊ 7 → typ F)
        (l : m north ≡ fst h ∘ P.inl)
        (r : (y : S₊ 10) → m y north ≡ b (P.inr y)) → Extends
      glue m l r = Tr.rec T.squash₁ (λ p → T.∣ (λ z → m (snd z) (fst z)) ,
        funExt (λ { (P.inl x) → funExt⁻ (sym l) x
                  ; (P.inr y) → sym (r y)
                  ; (P.push tt i) → p i }) ∣₁)
        (fst (isConnectedPathP 1 {A = λ i → b (P.push tt i) ≡ m north north}
          (isConnectedPath 2 connected _ _) (funExt⁻ (sym l) north) (sym (r north))))

  abstract
    kills : T.∥ Σ[ m ∈ (S₊ 10 → S₊ 7 → typ F) ]
      (m north ≡ fst h ∘ P.inl) × ((y : S₊ 10) → m y north ≡ b (P.inr y)) ∥₁ →
      (p : S₊∙ 16 →∙ F) → fst p ≡ fst h ∘ attach ∘ Iso.inv sphere →
      pos k ℤ[ π'Gr 15 F ]· S.∣ p ∣₂ ≡ 1π' 16
    kills product p eq = sym (scale 15 k p d marked) ∙ pointed (p ∘∙ d) (T.map (λ { (m , q) →
      m (toProd (P.inr tt)) , funExt (λ x →
        let t = Iso.inv sphere x
        in funExt⁻ eq (fst d x)
          ∙ cong (fst h) (cong attach (Iso.ret sphere (j t)) ∙ sym (natural t))
          ∙ funExt⁻ q (attach t)
          ∙ cong m (attach-null t)) }) (T.rec T.squash₁ (λ { (u , l , r) → glue u l r }) product))
