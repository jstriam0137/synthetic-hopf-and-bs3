{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SuspendedEtaChain where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (false; true; false≢true)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sum.Properties using (isProp⊎)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnectedFun; isConnectedFunSubtr; connectedTruncIso)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.Group.Pi3S2 using (π₂S³-gen-by-HopfMap)
open import Cubical.Homotopy.Group.Pi4S3.Summary using (π₄S³≡Bool)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; isSurjectiveSuspMap; isConnectedSuspMap)
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)

η₃ = suspMap 2 HopfMap
η₄ = suspMap 3 η₃
η₅ = suspMap 4 η₄

η-chain : S₊∙ 6 →∙ S₊∙ 3
η-chain = η₃ ∘∙ (η₄ ∘∙ η₅)

private
  ExponentTwo : Group ℓ-zero → Type₀
  ExponentTwo G = (x : fst G) → GroupStr._·_ (snd G) x x ≡ GroupStr.1g (snd G)

  boolSquare : ExponentTwo BoolGroup
  boolSquare false = refl
  boolSquare true = refl

four-three-square : ExponentTwo (π'Gr 3 (S₊∙ 3))
four-three-square = subst ExponentTwo (sym π₄S³≡Bool) boolSquare

private
  module TwoValues (G : Group ℓ-zero) (g : fst G)
    (square : GroupStr._·_ (snd G) g g ≡ GroupStr.1g (snd G)) where
    module P = GroupStr (snd G)
    Either : fst G → Type₀
    Either x = (x ≡ P.1g) ⊎ (x ≡ g)

    inv-eq : P.inv g ≡ g
    inv-eq = GroupTheory.·CancelL G g (P.·InvR g ∙ sym square)

    step : (x : fst G) → Either x → Either (g P.· x)
    step x (inl p) = inr (cong (g P.·_) p ∙ P.·IdR g)
    step x (inr p) = inl (cong (g P.·_) p ∙ square)

    scale : (z : ℤ) → Either (z ℤ[ G ]· g)
    scale (pos zero) = inl refl
    scale (pos (suc k)) = step _ (scale (pos k))
    scale (negsuc zero) = inr inv-eq
    scale (negsuc (suc k)) = subst (λ a → Either (a P.· (negsuc k ℤ[ G ]· g))) (sym inv-eq) (step (negsuc k ℤ[ G ]· g) (scale (negsuc k)))

  G₃ = π'Gr 3 (S₊∙ 3)
  module V = TwoValues G₃ ST.∣ η₃ ∣₂ (four-three-square ST.∣ η₃ ∣₂)
  E₂ = suspMapπ'Hom {A = S₊∙ 2} 2
  E₃ = suspMapπ'Hom {A = S₊∙ 3} 3
  E₄ = suspMapπ'Hom {A = S₊∙ 4} 4

ClassChoice : {G : Group ℓ-zero} (g x : fst G) → Type₀
ClassChoice {G} g x = T.∥ (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ g) ∥₁

four-three-choice : (x : fst G₃) → ClassChoice {G₃} ST.∣ η₃ ∣₂ x
four-three-choice x = T.map (λ { (y , p) → from y p }) (isSurjectiveSuspMap 0 x)
  where
  from : (y : π' 3 (S₊∙ 2)) → fst E₂ y ≡ x → V.Either x
  from y p = subst V.Either (sym (homPresℤ· E₂ ST.∣ HopfMap ∣₂ k) ∙ cong (fst E₂) (sym q) ∙ p)
    (V.scale k)
    where
    pair = π₂S³-gen-by-HopfMap y
    k = fst pair
    q = snd pair

private
  raise : (n : ℕ) (g : π' (suc (suc (suc n))) (S₊∙ (suc (suc n))))
    → ((x : _) → ClassChoice {π'Gr (suc (suc n)) (S₊∙ (suc (suc n)))} g x)
    → (x : _) → ClassChoice {π'Gr (suc (suc (suc n))) (S₊∙ (suc (suc (suc n))))} (fst (suspMapπ'Hom (suc (suc n))) g) x
  raise n g pick x = T.rec T.squash₁ (λ { (y , p) → T.map (cases y p) (pick y) }) (isSurjectiveSuspMap n x)
    where
    E = suspMapπ'Hom {A = S₊∙ (suc (suc n))} (suc (suc n))
    cases : (y : _) → fst E y ≡ x → (y ≡ 1π' _) ⊎ (y ≡ g) → (x ≡ 1π' _) ⊎ (x ≡ fst E g)
    cases y p (inl q) = inl (sym p ∙ cong (fst E) q ∙ IsGroupHom.pres1 (snd E))
    cases y p (inr q) = inr (sym p ∙ cong (fst E) q)

five-four-choice = raise 1 ST.∣ η₃ ∣₂ four-three-choice
six-five-choice = raise 2 ST.∣ η₄ ∣₂ five-four-choice

private
  Choice : {A B : Pointed₀} (a f : A →∙ B) → Type₀
  Choice {A} {B} a f = T.∥ (f ≡ const∙ A B) ⊎ (f ≡ a) ∥₁

  paths : {A B : Pointed₀} {a f : A →∙ B}
    → T.∥ (ST.∣ f ∣₂ ≡ ST.∣ const∙ A B ∣₂) ⊎ (ST.∣ f ∣₂ ≡ ST.∣ a ∣₂) ∥₁ → Choice a f
  paths = T.rec T.squash₁ λ { (inl p) → T.map inl (Iso.fun ST.PathIdTrunc₀Iso p)
                            ; (inr p) → T.map inr (Iso.fun ST.PathIdTrunc₀Iso p) }

  after-const : {A B C : Pointed₀} (f : B →∙ C) → f ∘∙ const∙ A B ≡ const∙ A C
  after-const {B = B} f = ΣPathP (refl , sym (lUnit (snd f))) ∙
    (λ i → (λ _ → snd f i) , λ j → snd f (i ∨ j))

  const-after : {A B C : Pointed₀} (f : A →∙ B) → const∙ B C ∘∙ f ≡ const∙ A C
  const-after f = ΣPathP (refl , sym (rUnit refl))

  composites : {A B C : Pointed₀} {a g : B →∙ C} {b f : A →∙ B}
    → Choice a g → Choice b f → Choice (a ∘∙ b) (g ∘∙ f)
  composites {g = g} {f = f} = T.map2 λ
    { (inl p) _ → inl (cong (_∘∙ f) p ∙ const-after f)
    ; (inr p) (inl q) → inl (cong (g ∘∙_) q ∙ after-const g)
    ; (inr p) (inr q) → inr (cong₂ _∘∙_ p q) }

η₃-choice : (f : S₊∙ 4 →∙ S₊∙ 3) → Choice η₃ f
η₃-choice f = paths (four-three-choice ST.∣ f ∣₂)

η₄-choice : (f : S₊∙ 5 →∙ S₊∙ 4) → Choice η₄ f
η₄-choice f = paths (five-four-choice ST.∣ f ∣₂)

η₅-choice : (f : S₊∙ 6 →∙ S₊∙ 5) → Choice η₅ f
η₅-choice f = paths (six-five-choice ST.∣ f ∣₂)

triple-choice : (f : S₊∙ 4 →∙ S₊∙ 3) (g : S₊∙ 5 →∙ S₊∙ 4) (k : S₊∙ 6 →∙ S₊∙ 5)
  → Choice η-chain (f ∘∙ (g ∘∙ k))
triple-choice f g k = composites (η₃-choice f) (composites (η₄-choice g) (η₅-choice k))

ThreeFactors : (S₊∙ 6 →∙ S₊∙ 3) → Type₀
ThreeFactors x = T.∥ Σ[ f ∈ (S₊∙ 4 →∙ S₊∙ 3) ] Σ[ g ∈ (S₊∙ 5 →∙ S₊∙ 4) ]
    Σ[ k ∈ (S₊∙ 6 →∙ S₊∙ 5) ] (x ≡ f ∘∙ (g ∘∙ k)) ∥₁

three-factors≃zero-or-eta : (x : S₊∙ 6 →∙ S₊∙ 3) → ThreeFactors x ≃ Choice η-chain x
three-factors≃zero-or-eta x = propBiimpl→Equiv T.squash₁ T.squash₁
  (T.rec T.squash₁ λ { (f , g , k , p) → subst (Choice η-chain) (sym p) (triple-choice f g k) })
  (T.map λ { (inl p) → const∙ _ _ , η₄ , η₅ , p ∙ sym (const-after (η₄ ∘∙ η₅))
           ; (inr p) → η₃ , η₄ , η₅ , p })


-- The two branches for each single leg are distinct. Suspension is
-- injective on components in the two dimensions used after η₃.
η₃-nonzero : ST.∣ η₃ ∣₂ ≡ 1π' 4 → ⊥
η₃-nonzero p = false≢true (subst (λ D → isProp (fst D)) π₄S³≡Bool all-equal false true)
  where
  all-unit : (x : fst G₃) → x ≡ 1π' 4
  all-unit x = T.rec (ST.squash₂ _ _) (λ { (inl q) → q ; (inr q) → q ∙ p }) (four-three-choice x)

  all-equal : isProp (fst G₃)
  all-equal x y = all-unit x ∙ sym (all-unit y)

private
  component-injective : {A B : Type₀} (f : A → B) → isConnectedFun 2 f
    → (a b : A) → ST.∣ f a ∣₂ ≡ ST.∣ f b ∣₂ → ST.∣ a ∣₂ ≡ ST.∣ b ∣₂
  component-injective f c a b p = cong (Iso.inv Tr.setTruncTrunc2Iso)
    (sym (Iso.ret k Tr.∣ a ∣) ∙ cong (Iso.inv k) (cong (Iso.fun Tr.setTruncTrunc2Iso) p)
      ∙ Iso.ret k Tr.∣ b ∣)
    where k = connectedTruncIso 2 f c

η₄-nonzero : ST.∣ η₄ ∣₂ ≡ 1π' 5 → ⊥
η₄-nonzero p = η₃-nonzero
  (component-injective (suspMap {A = S₊∙ 3} 3) (isConnectedSuspMap 3 2) η₃ (const∙ _ _)
    (p ∙ sym (IsGroupHom.pres1 (snd E₃))))

η₅-nonzero : ST.∣ η₅ ∣₂ ≡ 1π' 6 → ⊥
η₅-nonzero p = η₄-nonzero
  (component-injective (suspMap {A = S₊∙ 4} 4) (isConnectedFunSubtr 2 1 _ (isConnectedSuspMap 4 3)) η₄ (const∙ _ _)
    (p ∙ sym (IsGroupHom.pres1 (snd E₄))))

private
  distinct-choice : (G : Group ℓ-zero) (e x : fst G) → (e ≡ GroupStr.1g (snd G) → ⊥)
    → ClassChoice {G} e x → (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ e)
  distinct-choice G e x nonzero = T.rec (isProp⊎ (s x _) (s x _) (λ p q → nonzero (sym q ∙ p))) (λ t → t)
    where s = GroupStr.is-set (snd G)

classify₄₃ : (x : π' 4 (S₊∙ 3)) → (x ≡ 1π' 4) ⊎ (x ≡ ST.∣ η₃ ∣₂)
classify₄₃ x = distinct-choice G₃ ST.∣ η₃ ∣₂ x η₃-nonzero (four-three-choice x)
classify₅₄ : (x : π' 5 (S₊∙ 4)) → (x ≡ 1π' 5) ⊎ (x ≡ ST.∣ η₄ ∣₂)
classify₅₄ x = distinct-choice (π'Gr 4 (S₊∙ 4)) ST.∣ η₄ ∣₂ x η₄-nonzero (five-four-choice x)
classify₆₅ : (x : π' 6 (S₊∙ 5)) → (x ≡ 1π' 6) ⊎ (x ≡ ST.∣ η₅ ∣₂)
classify₆₅ x = distinct-choice (π'Gr 5 (S₊∙ 5)) ST.∣ η₅ ∣₂ x η₅-nonzero (six-five-choice x)
