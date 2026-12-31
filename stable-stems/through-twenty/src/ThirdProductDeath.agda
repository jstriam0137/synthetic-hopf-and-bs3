{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdProductDeath where

-- The fibre of the classifying map on S⁴ is S⁷. Since π₁₉(S⁷)
-- vanishes, nullity after mapping to BS³ is enough for the products
-- in degree 19. The delooping can live in any universe.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north)
import Cubical.HITs.Join as J
import Cubical.HITs.PropositionalTruncation as T
open import StemSeven.CircleExponents using (Exponent)
open import RimSpheres using (Bounds)

private module ThirdJoinDeath where
  -- An arbitrary class of π₉(S³) has zero seventh suspension.
  -- In particular its joins with S⁶ and S⁹ are null.
  open import Cubical.Foundations.Function using (_∘_; idfun)
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import StemSeven.TorsionTransfer using (inverse)
  open import CellObstruction using (Null; free)
  open import Cubical.HITs.Susp using (suspFun∙)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; compGroupHom)
  open import SuspendedClasses using (normalize)
  open import DesuspendPowers using (down)
  open import DeloopedWhitehead using (Vanishing)
  import StemSeven.JamesJoin as L
  import CofibrePowers as B

  private
    S : ℕ → Pointed₀
    S n = S₊∙ (suc n)

    E : (n : ℕ) → GroupHom (π'Gr 8 (S 2)) (π'Gr (n + 8) (S (n + 2)))
    E 0 = idGroupHom
    E (suc n) = compGroupHom (E n) (suspMapπ'Hom (n + 8))

    ordinary : (n : ℕ) → S 8 →∙ S 2 → S (n + 8) →∙ S (n + 2)
    ordinary 0 u = u
    ordinary (suc n) u = suspFun∙ (fst (ordinary n u))

    abstract
      computes : (n : ℕ) (u : S 8 →∙ S 2) → fst (E n) ST.∣ u ∣₂ ≡ ST.∣ ordinary n u ∣₂
      computes 0 u = refl
      computes (suc n) u = cong (fst (suspMapπ'Hom {A = S (n + 2)} (n + 8)))
        (computes n u) ∙ cong ST.∣_∣₂ (sym (normalize (n + 8) (ordinary n u)))

      join-null : (n : ℕ) {X Y : Type₀} (f : X → Y) → Null (L.up (suc n) f) →
        Null (J.join→ (idfun (S₊ n)) f)
      join-null n {X} {Y} f = T.map λ { (y , p) → invEq (L.left n Y) y , funExt λ x →
        sym (retEq (L.left n Y) _) ∙ cong (invEq (L.left n Y))
          (L.natural-left n f x ∙ funExt⁻ p (fst (L.left n X) x)) }

  module At (b : Bounds) (three : Exponent 3 (π'Gr 8 (S₊∙ 3))) where
    private
        vanishes : (n : ℕ) (u : S₊∙ 9 →∙ S₊∙ 3) → Exponent 2 (π'Gr (n + 8) (S (n + 2))) →
          Null (fst (ordinary n u))
        vanishes n u two = free (ordinary n u) (sym (computes n u)
          ∙ sym (snd (inverse 2 3 1 1 refl) G x (two x))
          ∙ GroupStr.·IdR (snd G) _ ∙ B.projects h 3 three ST.∣ u ∣₂)
          where
          G = π'Gr (n + 8) (S (n + 2))
          h = E n
          x = fst h ST.∣ u ∣₂

    abstract
      mixed : Vanishing (S₊∙ 6) (S₊∙ 9) (S₊∙ 3)
      mixed u = join-null 6 (fst u) (vanishes 7 u
        (down 16 9 15 2 (sphereConnected 10) (2 , refl) (Bounds.six b) north))

      square : Vanishing (S₊∙ 9) (S₊∙ 9) (S₊∙ 3)
      square u = join-null 9 (fst u) (vanishes 10 u
        (down 13 12 18 2 (sphereConnected 13) (5 , refl) (Bounds.six b) north))

open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Homotopy.Connected
open import StemSeven.NineRunExcision using (contract)
open import CellObstruction using (Null)
open import DeloopedWhitehead using (V; w; Vanishing)
import DeloopedLine
import DeloopedWhitehead

Kills : (A : Pointed₀) → Type₀
Kills A = (r : V A (S₊∙ 9) → S₊ 4)
  (f : S₊ 19 → J.join (typ A) (S₊ 9)) → Null (r ∘ w A (S₊∙ 9) ∘ f)

module At {ℓ : Level} (B : Pointed ℓ) (e : S₊∙ 3 ≃∙ Ω B)
    (seven : isContr (π' 19 (S₊∙ 7))) where
  private
    module L = DeloopedLine.At B (fst e)
    U = Σ (S₊ 4) L.D
    sphere : U ≃ S₊ 7
    sphere = compEquiv L.fibre (isoToEquiv (IsoSphereJoin 3 3))

    abstract
      point : (x : S₊ 4) → T.∥ north ≡ x ∥₁
      point x = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1
        (isConnectedSubtr 2 3 (sphereConnected 4)) north x))

      zero : (p : S₊ 19 → U) → Null (fst ∘ p)
      zero p = T.map (λ h → fst (invEq sphere north) , funExt λ x →
        cong fst (sym (retEq sphere (p x)) ∙ cong (invEq sphere) (funExt⁻ h x)))
        (contract 18 {A = S₊∙ 7} (isConnectedSubtr 2 6 (sphereConnected 7))
          (λ x → isContr→isProp seven x (1π' 19)) (fst sphere ∘ p) north)

      detects : (p : S₊ 19 → S₊ 4) → DeloopedWhitehead.Null (L.j ∘ p) → Null p
      detects p = T.rec T.squash₁ λ { (z , h) → T.rec T.squash₁
        (λ q → zero (λ x → p x , cong L.j q ∙ funExt⁻ h north ∙ sym (funExt⁻ h x)))
        (point (p north)) }

  abstract
    vanishes : (A : Pointed₀) → Vanishing A (S₊∙ 9) (S₊∙ 3) → Kills A
    vanishes A v r f = T.rec T.squash₁ (λ p → detects _ (T.map (λ { (z , q) → z , cong (_∘ f) q })
      (DeloopedWhitehead.At.vanish A (S₊∙ 9) (S₊∙ 3) B e v (L.j ∘ r) (sym (cong L.j p)))))
      (point (r (P.inl north)))

  module With (b : Bounds) (three : Exponent 3 (π'Gr 8 (S₊∙ 3))) where
    private module S = ThirdJoinDeath.At b three
    abstract
      mixed : Kills (S₊∙ 6)
      mixed = vanishes (S₊∙ 6) S.mixed

      square : Kills (S₊∙ 9)
      square = vanishes (S₊∙ 9) S.square
