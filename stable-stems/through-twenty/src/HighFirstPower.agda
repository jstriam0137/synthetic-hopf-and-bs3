{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HighFirstPower where

-- Raise the first power to degree 27, then apply it to the fibre
-- of tripling to obtain a map on mod-three classes in degree 26.

open import Cubical.Foundations.Prelude

private module TernaryCoefficientFibre where
  open import Cubical.Foundations.Equiv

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

  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Tactics.NatSolver

  module At (n : ℕ) where
    private
      m = suc (suc n)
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
    import StemSeven.JamesModThree as J
    module Model = J.At (suc n)
    open Model hiding (connected)

    private
      b = 0ₖ m
      term : K → Unit
      term _ = tt
      module BM = BlakersMassey□ term three m (suc n)
        (isConnected→isConnectedFun (suc m) (isConnectedKn (suc n))) tripling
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
        total : isConnectedFun (m + suc n) Full
        total = isConnectedFunCancel (fst (totalEquiv three)) Full (suc n + suc n)
          (isEquiv→isConnected _ (snd (totalEquiv three)) (suc n + suc n))
          (subst (isConnectedFun (m + suc n)) tri
            (isConnectedComp (fst forget) BM.toPullback (m + suc n) (isEquiv→isConnected _ (snd forget) (m + suc n))
              BM.isConnected-toPullback))

        connected : isConnectedFun (suc m) (gap b)
        connected = isConnectedFunSubtr (suc m) n _ (subst (λ k → isConnectedFun k (gap b)) (solveℕ!)
          (TotalFunConnected→FunConnected {A = K} {B = fiber three} {C = A} gap (m + suc n) total b))

      τ : C → Z
      τ = Tr.∣_∣ₕ

      abstract
        unit : isConnectedFun (suc (suc m)) τ
        unit = elim.isConnectedPrecompose τ (suc (suc m))
          (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , λ s → refl)

        detect : {X Y : Type₀} (f : X → Y) → isOfHLevel (suc m) X → isOfHLevel (suc m) Y →
          isConnectedFun (suc m) f → isEquiv f
        detect f hx hy c .equiv-proof y = isContrRetract Tr.∣_∣ₕ
          (Tr.rec (isOfHLevelΣ (suc m) hx (λ _ → isOfHLevelPath (suc m) hy _ _)) (λ u → u))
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
        conn : isConnectedFun (suc m) from
        conn = isConnectedComp shift (loop-edge ∘ gap b) (suc m)
          (isEquiv→isConnected shift (compPathl-isEquiv (sym (cong τ (edge b)))) (suc m))
          (isConnectedComp loop-edge (gap b) (suc m)
            (isConnectedCong (suc m) τ unit {a₀ = P.inl tt} {a₁ = inj b}) connected)

    comparison : F ≃ L
    comparison = from , detect from (level m b) (isOfHLevelPath' (suc m) truncated _ _) conn

    abstract
      private
        cancel : {X Y W : Type₀} (u : X → Y) (v : Y → W) (a : X)
          (t : Y) (q : t ≡ u a) (p : a ≡ a) →
          sym (cong v q) ∙ cong v (q ∙ cong u p) ≡ cong (v ∘ u) p
        cancel u v a t q p = cong (sym (cong v q) ∙_) (cong-∙ v q (cong u p))
          ∙ compPathl-cancel (sym (cong v q)) (cong (v ∘ u) p)

      triangle : (p : b ≡ b) → fst comparison (b , p) ≡ cong ρ p
      triangle = cancel inj τ b (P.inl tt) (edge b)

    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.GroupoidLaws using (lUnit; rCancel)
    open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
    open import Cubical.ZCohomology.Base

    module Based (T : Pointed₀) (f : coHomK-ptd m →∙ T)
      (h : (x : coHomK m) → fst f (Model.three x) ≡ pt T) where
      q : fiber Model.three b → typ (Ω T)
      q (x , p) = sym (snd f) ∙∙ ((h b ∙ sym (h x)) ∙ cong (fst f) p) ∙∙ snd f

      induced : L → typ (Ω T)
      induced = q ∘ invEq comparison

      abstract
        reduction : (p : b ≡ b) → induced (cong Model.ρ p) ≡ fst (Ω→ f) p
        reduction p = cong q (cong (invEq comparison) (sym (triangle p))
          ∙ retEq comparison (b , p))
          ∙ cong (λ t → sym (snd f) ∙∙ t ∙∙ snd f)
            (cong (_∙ cong (fst f) p) (rCancel (h b)) ∙ sym (lUnit (cong (fst f) p)))

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_)
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
open import StemSeven.ReducedPower using (ThreeLaw; module With)
open import StemSeven.LoopCoefficient using (triple)
open import StemSeven.JamesModThree using (module Nine)
open import RaiseFirstPower using (raise; down; module HigherAdditive)
open import TernaryCoefficientTower using (module Top; module Lower; module Coeff; iterate)
open import ReducedFourthPower using (V)
import StemSeven.CubeReduction as R
module F = TernaryCoefficientFibre

module X = Top 30
module B = Lower X.initial
W = Ω X.Y
Z = Ω W
module Base = Coeff (iterate 8 22 B.next)

private
  module A = Coeff B.next
  module M = F.At 25

  lift₉ : Nine.C → typ (RaiseFirstPower.Loops 22 W)
  lift₉ (P.inl tt) = refl
  lift₉ (P.inr x) = fst Base.op x
  lift₉ (P.push x i) = Base.three x (~ i)

-- Coefficient comparison used to normalize the six-dimensional Euler test.
raise₉ : R.Y →∙ RaiseFirstPower.Loops 22 W
raise₉ = Tr.rec Base.level lift₉ , snd Base.op

private
  abstract
    triples : (T : Pointed₀) (f : coHomK-ptd 27 →∙ Ω T) →
      ((x y : coHomK 27) → fst f (x +ₖ y) ≡ fst f x ∙ fst f y) →
      ((p : typ (Ω T)) → p ∙ (p ∙ p) ≡ refl) →
      (x : coHomK 27) → fst f (triple x) ≡ refl
    triples T f a e x = a x (x +ₖ x) ∙ cong (fst f x ∙_) (a x x) ∙ e (fst f x)

module On (h : ThreeLaw) where
  low = raise₉ ∘∙ With.p₅ h
  private
    u = raise 22 {T = W} A.level low

  opaque
    operation : coHomK-ptd 27 →∙ W
    operation = fst u

    normalization : down 22 operation ≡ low
    normalization = snd u

  private
    abstract
      additive : (x y : coHomK 27) → fst operation (x +ₖ y) ≡ fst operation x ∙ fst operation y
      additive = HigherAdditive.additive 22 X.Y A.level operation

      kill : (x : coHomK 27) → fst operation (triple x) ≡ refl
      kill = triples X.Y operation additive B.exponent

    module C = M.Based W operation kill

  opaque
    power : V →∙ Z
    power = C.induced , C.reduction refl ∙ snd (Ω→ operation)

    on-integral : (x : coHomK 26) →
      fst power (cong M.Model.ρ (Kn→ΩKn+1 26 x)) ≡ fst (Ω→ operation) (Kn→ΩKn+1 26 x)
    on-integral x = C.reduction (Kn→ΩKn+1 26 x)
