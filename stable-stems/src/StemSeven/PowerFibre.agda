{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.PowerFibre where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv

private
  module TriplingLevel where
    -- The fibre of tripling in K(ℤ,n) has no homotopy in degree n.
    -- Looping reduces this to injectivity of multiplication by three in ℤ.
    open import Cubical.Foundations.Univalence using (pathToEquiv)
    open import Cubical.Foundations.Equiv.Properties using (congEquiv)
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.GroupoidLaws using (∙∙lCancel)
    open import Cubical.Functions.Fibration using (fiber≡)
    open import Cubical.Data.Nat using (ℕ; zero; suc)
    open import Cubical.Data.Int using (ℤ; pos; isSetℤ)
    open import Cubical.Data.Int.Order using (isAntisym≤; ≤-o·-cancel; weaken≡→≤)
    open import Cubical.Data.Sigma using (Σ≡Prop; Σ-cong-equiv-snd; Σ-cong-equiv-fst)
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure using (_+ₖ_; 0ₖ; ∙≡+₁; ∙≡+₂)
    open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn≃ΩKn+1; Kn→ΩKn+1; Kn→ΩKn+1-hom)
    open import StemSeven.LoopCoefficient using (triple)

    private
      abstract
        mono : (a b : ℤ) → triple {n = 0} a ≡ triple {n = 0} b → a ≡ b
        mono a b p = isAntisym≤ (≤-o·-cancel {k = 2} (weaken≡→≤ p))
          (≤-o·-cancel {k = 2} (weaken≡→≤ (sym p)))

        change : {X Y : Type₀} (f : X → X) (g : Y → Y) (e : X ≃ Y)
          → ((x : X) → fst e (f x) ≡ g (fst e x))
          → (y : Y) → fiber f (invEq e y) ≃ fiber g y
        change f g e h y = compEquiv
          (Σ-cong-equiv-snd (λ x → compEquiv (congEquiv e)
            (pathToEquiv (cong₂ _≡_ (h x) (secEq e y)))))
          (Σ-cong-equiv-fst {B = λ z → g z ≡ y} e)

        raise : (n : ℕ) → isOfHLevelFun (suc n) (triple {n = n}) →
          isOfHLevelFun (suc n) (cong {x = 0ₖ (suc n)} {y = 0ₖ (suc n)} (triple {n = suc n}))
        raise zero h p = isOfHLevelRespectEquiv 1
          (change triple (cong (triple {n = 1})) (Kn≃ΩKn+1 {n = 0}) loops p) (h _)
          where
          loops : (x : coHomK 0) → Kn→ΩKn+1 0 (triple x) ≡ cong triple (Kn→ΩKn+1 0 x)
          loops x = Kn→ΩKn+1-hom 0 x (x +ₖ x) ∙ cong (Kn→ΩKn+1 0 x ∙_) (Kn→ΩKn+1-hom 0 x x)
            ∙ ∙≡+₁ _ _ ∙ cong (cong₂ _+ₖ_ (Kn→ΩKn+1 0 x)) (∙≡+₁ _ _)
        raise (suc n) h p = isOfHLevelRespectEquiv (suc (suc n))
          (change triple (cong (triple {n = suc (suc n)})) (Kn≃ΩKn+1 {n = suc n}) loops p) (h _)
          where
          loops : (x : coHomK (suc n)) → Kn→ΩKn+1 (suc n) (triple x)
            ≡ cong triple (Kn→ΩKn+1 (suc n) x)
          loops x = Kn→ΩKn+1-hom (suc n) x (x +ₖ x)
            ∙ cong (Kn→ΩKn+1 (suc n) x ∙_) (Kn→ΩKn+1-hom (suc n) x x)
            ∙ ∙≡+₂ n _ _ ∙ cong (cong₂ _+ₖ_ (Kn→ΩKn+1 (suc n) x)) (∙≡+₂ n _ _)

    abstract
      level : (n : ℕ) → isOfHLevelFun (suc n) (triple {n = n})
      level zero z (a , p) (b , q) = Σ≡Prop (λ _ → isSetℤ _ _) (mono a b (p ∙ sym q))
      level (suc n) z = isOfHLevelΩ→isOfHLevel n λ x →
        subst (isOfHLevel (suc n)) (sym (fiber≡ x x))
          (low (fst x) (snd x ∙∙ refl ∙∙ sym (snd x)))
        where
        K : Type₀
        K = coHomK (suc n)
        o : K
        o = 0ₖ (suc n)
        law : (x : K) → Type₀
        law x = isOfHLevelFun (suc n) (cong {x = x} {y = x} (triple {n = suc n}))
        start : law o
        start = raise n (level n)
        low : (x : K) → law x
        low x = Tr.rec (isPropΠ (λ _ → isPropIsOfHLevel _))
          (λ p → subst law p start)
          (fst (isConnectedSubtr' n 1 (isConnectedPath (suc n) (isConnectedKn n) o x)))

private
  module NinthCoefficient where
    -- Compute the loops of the truncated mod-three cofiber by excision.
    -- The triangle identifies the inclusion of ordinary integral loops.
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.Path using (compPathl-cancel; compPathl-isEquiv)
    open import Cubical.Foundations.GroupoidLaws using (rUnit; cong-∙)
    open import Cubical.Functions.Fibration using (totalEquiv)
    open import Cubical.Data.Unit using (Unit; tt)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
    open import Cubical.ZCohomology.GroupStructure using (0ₖ)
    open import Cubical.ZCohomology.Properties using (isConnectedKn)
    open TriplingLevel using (level)
    open import StemSeven.JamesModThree using (module Nine)
    open Nine hiding (connected)

    private
      b = 0ₖ 9
      term : K → Unit
      term _ = tt
      module BM = BlakersMassey□ term three 9 8
        (isConnected→isConnectedFun 10 (isConnectedKn 8)) tripling
      inj : K → C
      inj = P.inr
      edge : (x : K) → Path C (P.inl tt) (inj (three x))
      edge = P.push
      A : K → Type₀
      A x = Path C (P.inl tt) (inj x)
      gap : (x : K) → fiber three x → A x
      gap x (t , p) = edge t ∙ cong inj p

      forget : Σ _ BM.PushoutPath× ≃ Σ K A
      forget = isoToEquiv (iso (λ { ((tt , y) , q) → y , q }) (λ { (y , q) → (tt , y) , q })
        (λ _ → refl) (λ _ → refl))

      Full : Σ K (fiber three) → Σ K A
      Full = TotalFun {A = K} {B = fiber three} {C = A} gap

      step : K → Σ K A
      step x = three x , edge x
      tri : step ≡ Full ∘ fst (totalEquiv three)
      tri t x = three x , rUnit (edge x) t

      abstract
        total : isConnectedFun 17 Full
        total = isConnectedFunCancel (fst (totalEquiv three)) Full 16
          (isEquiv→isConnected _ (snd (totalEquiv three)) 16)
          (subst (isConnectedFun 17) tri
            (isConnectedComp (fst forget) BM.toPullback 17 (isEquiv→isConnected _ (snd forget) 17)
              BM.isConnected-toPullback))

        connected : isConnectedFun 10 (gap b)
        connected = isConnectedFunSubtr 10 7 _
          (TotalFunConnected→FunConnected {A = K} {B = fiber three} {C = A} gap 17 total b)

      τ : C → Z
      τ = Tr.∣_∣ₕ

      abstract
        unit : isConnectedFun 11 τ
        unit = elim.isConnectedPrecompose τ 11
          (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , λ s → refl)

        detect : {X Y : Type₀} (f : X → Y) → isOfHLevel 10 X → isOfHLevel 10 Y →
          isConnectedFun 10 f → isEquiv f
        detect f hx hy c .equiv-proof y = isContrRetract Tr.∣_∣ₕ
          (Tr.rec (isOfHLevelΣ 10 hx (λ _ → isOfHLevelPath 10 hy _ _)) (λ u → u))
          (λ _ → refl) (c y)

    F = fiber three b
    L = Path Z (ρ b) (ρ b)

    private
      M = τ (P.inl tt) ≡ ρ b
      loop-edge : A b → M
      loop-edge = cong τ
      shift : M → L
      shift = sym (cong τ (edge b)) ∙_
      from : F → L
      from = shift ∘ loop-edge ∘ gap b
      abstract
        conn : isConnectedFun 10 from
        conn = isConnectedComp shift (loop-edge ∘ gap b) 10
          (isEquiv→isConnected shift (compPathl-isEquiv (sym (cong τ (edge b)))) 10)
          (isConnectedComp loop-edge (gap b) 10
            (isConnectedCong 10 τ unit {a₀ = P.inl tt} {a₁ = inj b}) connected)

    comparison : F ≃ L
    comparison = from , detect from (level 9 b) (isOfHLevelPath' 10 truncated _ _) conn

    abstract
      private
        cancel : {X Y W : Type₀} (u : X → Y) (v : Y → W) (a : X)
          (t : Y) (q : t ≡ u a) (p : a ≡ a) →
          sym (cong v q) ∙ cong v (q ∙ cong u p) ≡ cong (v ∘ u) p
        cancel u v a t q p = cong (sym (cong v q) ∙_) (cong-∙ v q (cong u p))
          ∙ compPathl-cancel (sym (cong v q)) (cong (v ∘ u) p)

      triangle : (p : b ≡ b) → fst comparison (b , p) ≡ cong ρ p
      triangle = cancel inj τ b (P.inl tt) (edge b)

-- The mod-three input is the fibre of 3 on K(ℤ,9). Compare
-- the integral operation on its defining path with the chosen
-- nullhomotopy on multiples of three.
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit; rCancel)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ)
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
open import StemSeven.ReducedPower using (ThreeLaw; eight)
open import StemSeven.PowerCoefficients using (T₁₂; T₁₃)
open import StemSeven.JamesModThree using (module Nine)
open NinthCoefficient using (comparison; triangle)
import StemSeven.HigherPower as H

private
  module Based (T : Pointed₀) (f : coHomK-ptd 9 →∙ T)
    (h : (x : coHomK 9) → fst f (Nine.three x) ≡ pt T) where
    b = 0ₖ 9
    q : fiber Nine.three b → typ (Ω T)
    q (x , p) = sym (snd f) ∙∙ ((h b ∙ sym (h x)) ∙ cong (fst f) p) ∙∙ snd f

    from : typ eight → typ (Ω T)
    from = q ∘ invEq comparison

    abstract
      reduction : (p : b ≡ b) → from (cong Nine.ρ p) ≡ fst (Ω→ f) p
      reduction p = cong q (cong (invEq comparison) (sym (triangle p))
        ∙ retEq comparison (b , p))
        ∙ cong (λ t → sym (snd f) ∙∙ t ∙∙ snd f)
          (cong (_∙ cong (fst f) p) (rCancel (h b)) ∙ sym (lUnit (cong (fst f) p)))

module On (h : ThreeLaw) where
  private
    module P = H.On h
    module B = Based T₁₃ P.p₉ P.triple-null

  ψ : typ eight → typ T₁₂
  ψ = B.from

  abstract
    on-integral : (x : coHomK 8) → ψ (cong Nine.ρ (Kn→ΩKn+1 8 x)) ≡ fst P.p₈ x
    on-integral x = B.reduction (Kn→ΩKn+1 8 x) ∙ P.at-eight x
