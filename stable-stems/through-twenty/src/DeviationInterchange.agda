{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DeviationInterchange where

-- Double deviation in a loop space. The discrepancy between the two
-- orders of expansion is the commutator of the two opposite corners.
-- Only the indicated commutations are needed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; assoc; lCancel; rCancel; symDistr)
open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)

δ : {X : Type₀} {x : X} → (x ≡ x) → (x ≡ x) → (x ≡ x) → x ≡ x
δ p q r = sym p ∙ r ∙ sym q

module _ {X : Type₀} {x : X} where
  private L = x ≡ x

  abstract
    δ-L : {p q r : L} → p ≡ refl → r ≡ q → δ p q r ≡ refl
    δ-L {p} {q} {r} a b = cong₂ (λ z w → δ z q w) a b ∙ sym (lUnit _) ∙ rCancel q

    δ-R : {p q r : L} → q ≡ refl → r ≡ p → δ p q r ≡ refl
    δ-R {p} {q} {r} a b = cong₂ (δ p) a b ∙ cong (sym p ∙_) (sym (rUnit p)) ∙ lCancel p

    δ-unit : {p q r : L} → p ≡ refl → q ≡ refl → r ≡ refl → δ p q r ≡ refl
    δ-unit a b c = δ-L a (c ∙ sym b)

    reverse : (p q r : L) → p ∙ sym r ≡ sym r ∙ p → q ∙ sym r ≡ sym r ∙ q → p ∙ q ≡ q ∙ p →
      δ (sym p) (sym q) (sym r) ≡ sym (δ p q r)
    reverse p q r pr qr pq = assoc p (sym r) q ∙ cong (_∙ q) pr
      ∙ sym (assoc (sym r) p q) ∙ cong (sym r ∙_) pq ∙ assoc (sym r) q p
      ∙ cong (_∙ p) (sym qr) ∙ cong (_∙ p) (sym (symDistr r (sym q))) ∙ sym (symDistr (sym p) _)

  private
    m : L → L → L → L
    m a b c = a ∙ b ∙ c
    abstract
      recover : (p q r : L) → m p (δ p q r) q ≡ r
      recover p q r = cong (p ∙_) (sym (assoc (sym p) (r ∙ sym q) q)
        ∙ cong (sym p ∙_) (compPathr-cancel q r)) ∙ compPathl-cancel p r

      split : (a b c d : L) → m a b c ∙ d ≡ a ∙ b ∙ c ∙ d
      split a b c d = sym (assoc a (b ∙ c) d) ∙ cong (a ∙_) (sym (assoc b c d))

      switch : (a b c : L) → a ∙ b ≡ b ∙ a → a ∙ b ∙ c ≡ b ∙ a ∙ c
      switch a b c p = assoc a b c ∙ cong (_∙ c) p ∙ sym (assoc b a c)

      reorder : (a b c d s t u v w : L) → c ∙ u ≡ u ∙ c → v ∙ b ≡ b ∙ v →
        m (m a s c) (m u w v) (m b t d) ≡ m (m a s u) (m c w b) (m v t d)
      reorder a b c d s t u v w cu vb = split a s c _
        ∙ cong (λ z → a ∙ s ∙ z)
          (cong (c ∙_) (split u w v _) ∙ switch c u _ cu
          ∙ cong (λ z → u ∙ c ∙ w ∙ z) (switch v b _ vb)
          ∙ cong (u ∙_) (sym (split c w b _)))
        ∙ sym (split a s u _)

      cancel : (p q a b : L) → m p a q ≡ m p b q → a ≡ b
      cancel p q a b h = sym (compPathr-cancel (sym q) a)
        ∙ cong (_∙ sym q) (sym (compPathl-cancel (sym p) (a ∙ q))
          ∙ cong (sym p ∙_) h ∙ compPathl-cancel (sym p) (b ∙ q))
        ∙ compPathr-cancel (sym q) b

      expand : (a b c d A B C D E : L) →
        let u = δ a b A ; v = δ c d B ; s = δ a c C ; t = δ b d D ; w = δ u v (δ C D E)
        in m (m a s c) (m u w v) (m b t d) ≡ E
      expand a b c d A B C D E = cong₃ m (recover a c C)
        (recover (δ a b A) (δ c d B) (δ C D E)) (recover b d D) ∙ recover C D E

  abstract
    interchange : (a b c d A B C D E : L) →
      let u = δ a b A ; v = δ c d B ; s = δ a c C ; t = δ b d D
          Φ = δ s t (δ A B E) ; Ψ = δ u v (δ C D E)
      in b ∙ s ≡ s ∙ b → t ∙ c ≡ c ∙ t → c ∙ u ≡ u ∙ c → v ∙ b ≡ b ∙ v →
          u ∙ s ≡ s ∙ u → t ∙ v ≡ v ∙ t →
          b ∙ Φ ∙ c ≡ c ∙ Ψ ∙ b
    interchange a b c d A B C D E bs tc cu vb us tv =
      cancel (m a s u) (m v t d) (m b Φ c) (m c Ψ b)
        (cong₂ (λ i j → m (a ∙ i) (m b Φ c) j) (sym us) (assoc v t d ∙ cong (_∙ d) (sym tv) ∙ sym (assoc t v d))
        ∙ sym (reorder a c b d u v s t Φ bs tc)
        ∙ expand a c b d C D A B E ∙ sym (expand a b c d A B C D E)
        ∙ reorder a b c d s t u v Ψ cu vb)
      where
      s t u v Φ Ψ : L
      s = δ a c C
      t = δ b d D
      u = δ a b A
      v = δ c d B
      Φ = δ s t (δ A B E)
      Ψ = δ u v (δ C D E)

    discrepancy : (b c Φ Ψ : L) → b ∙ Φ ∙ c ≡ c ∙ Ψ ∙ b →
      Ψ ∙ b ≡ b ∙ Ψ → Ψ ∙ c ≡ c ∙ Ψ →
      b ∙ (Φ ∙ sym Ψ) ∙ c ≡ c ∙ b
    discrepancy b c Φ Ψ h b' c' = cong (b ∙_)
      (sym (assoc Φ (sym Ψ) c) ∙ cong (Φ ∙_) step)
      ∙ cong (λ z → b ∙ z) (assoc Φ c (sym Ψ))
      ∙ assoc b (Φ ∙ c) (sym Ψ)
      ∙ cong (_∙ sym Ψ) (h ∙ cong (c ∙_) b' ∙ assoc c b Ψ)
      ∙ compPathr-cancel (sym Ψ) (c ∙ b)
      where
      step : sym Ψ ∙ c ≡ c ∙ sym Ψ
      step = cong (sym Ψ ∙_) (sym (compPathr-cancel (sym Ψ) c)
          ∙ cong (_∙ sym Ψ) (sym c') ∙ sym (assoc Ψ c (sym Ψ)))
        ∙ compPathl-cancel (sym Ψ) _
