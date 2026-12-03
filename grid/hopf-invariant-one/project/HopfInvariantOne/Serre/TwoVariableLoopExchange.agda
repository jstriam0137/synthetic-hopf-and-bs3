{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.TwoVariableLoopExchange where

-- Commuting the two loop variables in pointwise evaluation produces
-- one inverse.  Both mapping-space basepoint homotopies are explicit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path using (flipSquare; sym≡flipSquare)
open import Cubical.Data.Nat using (zero)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙; ΩfunExtIso; EH)
open import HopfInvariantOne.Serre.LESBoundaryInterchange using (inverse-loop)
open import HopfInvariantOne.Serre.LESBoundaryNormalization using (loop-preserves-inverse)
import HopfInvariantOne.Serre.LoopPairingNaturality as One
import HopfInvariantOne.Geometry.SmashFactorNaturality as F

private variable ℓ : Level

onMaps : (B D : Pointed ℓ) → (B →∙ D ∙) →∙ (Ω B →∙ Ω D ∙)
onMaps B D .fst = Ω→
onMaps B D .snd i .fst _ = ∙∙lCancel (refl {x = pt D}) i
onMaps B D .snd i .snd j = ∙∙lCancel (refl {x = pt D}) (i ∨ j)

close-independent : (D : Pointed ℓ) {r : typ (Ω D)} (a b : r ≡ refl) (p : r ≡ r)
  → (sym a ∙∙ p ∙∙ a) ≡ (sym b ∙∙ p ∙∙ b)
close-independent D a b p = J (λ r t → (b : r ≡ refl) (p : r ≡ r)
    → (t ∙∙ p ∙∙ sym t) ≡ (sym b ∙∙ p ∙∙ b)) base (sym a) b p
  where
  base : (b p : typ (Ω (Ω D))) → (refl ∙∙ p ∙∙ refl) ≡ (sym b ∙∙ p ∙∙ b)
  base b p = sym (rUnit p) ∙ sym (doubleCompPath-elim' (sym b) p b
      ∙ cong (sym b ∙_) (EH {A = D} zero p b)
      ∙ assoc (sym b) b p ∙ cong (_∙ p) (lCancel b) ∙ sym (lUnit p))

module At (B D : Pointed ℓ) (γ : typ (Ω (B →∙ D ∙))) (p : typ (Ω B)) where
  u = One.loop-evaluation B D .fst γ
  transposed = One.loop-evaluation (Ω B) (Ω D) .fst (Ω→ (onMaps B D) .fst γ) .fst p
  looped = Ω→ u .fst p
  η : (refl ∙∙ refl ∙∙ refl) ≡ (refl {x = pt D})
  η = ∙∙lCancel refl
  row : Path (typ (Ω D)) (refl ∙∙ refl ∙∙ refl) (refl ∙∙ refl ∙∙ refl)
  row i = Ω→ (γ i) .fst p
  transposed-word : transposed ≡ (sym η ∙∙ row ∙∙ η)
  transposed-word = cong-∙∙ (λ h → h .fst p) (sym (onMaps B D .snd))
    (cong (onMaps B D .fst) γ) (onMaps B D .snd)

  read-coordinate : (i : I) → flipSquare looped i ≡ row i
  read-coordinate i = cong-∙∙ (λ q → q i) (sym (u .snd)) (cong (u .fst) p) (u .snd)
  base-change : refl ≡ (refl ∙∙ refl ∙∙ refl)
  base-change = read-coordinate i0
  flip-word : flipSquare looped ≡ (base-change ∙∙ row ∙∙ sym base-change)
  flip-word = cong fst (compPath-unique base-change row (sym base-change)
    (flipSquare looped , λ k i → read-coordinate i (~ k))
    (_ , doubleCompPath-filler base-change row (sym base-change)))
  exchange : transposed ≡ Ω→ u .fst (sym p)
  exchange = transposed-word ∙ close-independent D η (sym base-change) row
    ∙ sym flip-word ∙ sym (sym≡flipSquare looped) ∙ sym (loop-preserves-inverse u p)

second : {A B D : Pointed ℓ} → (A →∙ (B →∙ D ∙)) → A →∙ (Ω B →∙ Ω D ∙)
second {B = B} {D = D} f = onMaps B D ∘∙ f

evaluation-square : (B D : Pointed ℓ)
  → One.loop-evaluation (Ω B) (Ω D) ∘∙ Ω→ (onMaps B D)
    ≡ F.precompose-map (inverse-loop B) (Ω (Ω D)) ∘∙ (onMaps B (Ω D) ∘∙ One.loop-evaluation B D)
evaluation-square B D = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath _ _))
  (funExt λ γ → →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (At.exchange B D γ)))

exchange : {A B D : Pointed ℓ} (q : A →∙ (B →∙ D ∙))
  → One.loop-curried (second q) ≡ F.precompose-map (inverse-loop B) (Ω (Ω D))
      ∘∙ second (One.loop-curried q)
exchange {B = B} {D = D} q =
  cong (ev ∘∙_) (Ω→∘∙ (onMaps B D) q)
  ∙ sym (∘∙-assoc ev (Ω→ (onMaps B D)) (Ω→ q))
  ∙ cong (_∘∙ Ω→ q) (evaluation-square B D)
  ∙ ∘∙-assoc pre (onMaps B (Ω D) ∘∙ One.loop-evaluation B D) (Ω→ q)
  ∙ cong (pre ∘∙_) (∘∙-assoc (onMaps B (Ω D)) (One.loop-evaluation B D) (Ω→ q))
  where
  ev = One.loop-evaluation (Ω B) (Ω D)
  pre = F.precompose-map (inverse-loop B) (Ω (Ω D))
