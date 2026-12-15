{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphereSections where

-- A common model for the first r stems, at any nonnegative cutoff r.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (idEquiv; isEquiv; secEq; compEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; ≤-+ˡ; ≤-suc)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (ΩSuspAdjointIso; toSuspPointed; toSusp)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
  using (isConnectedFun; isConnectedFunSubtr; isConnectedFun≤; connectedTruncEquiv; module elim)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Homotopy.Group.Base
  using (πGr; π'Gr; π'∘∙Hom; πIso; GrIso-πΩ-π; π'Gr≅πGr)
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ⁻; botᵣIso; hom-botᵣ⁻'; suspMap)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; BijectionIso)
open import Cubical.Algebra.Group.MorphismProperties
  using (GroupIso→GroupEquiv; BijectionIsoToGroupEquiv; makeIsGroupHom; compGroupHom
        ; compGroupEquiv; invGroupEquiv; idGroupEquiv)
open import HopfKernel.AttachmentKernel using (post-injective; post-surjective)
open import StemSeven.SphereSection public using (OmegaSpectrum; level; deloop)

-- π₀ uses the first space, so its group law needs no separate construction.
πˢ : ℕ → OmegaSpectrum → Group₀
πˢ zero E = πGr 0 (level E (pos 1))
πˢ (suc s) E = πGr s (level E (pos 0))

module Read (E : OmegaSpectrum) where
  private
    next : (n i : ℕ) → GroupEquiv (πGr n (level E (pos i)))
      (πGr (suc n) (level E (pos (suc i))))
    next n i = compGroupEquiv (πIso (deloop E (pos i)) n)
      (GroupIso→GroupEquiv (GrIso-πΩ-π {A = level E (pos (suc i))} n))

  -- Express πₛ at any positive spectrum level 1 + d.
  at-level : (s d : ℕ) → GroupEquiv (πˢ s E) (πGr (d + s) (level E (pos (suc d))))
  at-level zero zero = idGroupEquiv
  at-level (suc s) zero = next s 0
  at-level s (suc d) = compGroupEquiv (at-level s d) (next (d + s) (suc d))

  as-maps : (s d : ℕ) → GroupEquiv (πˢ s E) (π'Gr (d + s) (level E (pos (suc d))))
  as-maps s d = compGroupEquiv (at-level s d)
    (invGroupEquiv (GroupIso→GroupEquiv (π'Gr≅πGr (d + s) (level E (pos (suc d))))))

-- Above the cutoff take the (n+r)-type of Sⁿ at n = 2+r+k.
-- The h-level index is two higher than the truncation degree.
module Section (r : ℕ) where
  private
    n h : ℕ → ℕ
    n k = 2 + (k + r)
    h k = 4 + (k + (r + r))

  high : ℕ → Pointed₀
  high k = T.hLevelTrunc∙ (h k) (S₊∙ (n k))

  private
    stable : (k : ℕ) → isConnectedFun (h k) (fst (toSuspPointed (S₊∙ (n k))))
    stable k = isConnectedFunSubtr (h k) k _
      (subst (λ m → isConnectedFun m (fst (toSuspPointed (S₊∙ (n k))))) arith
        (isConnectedσ (suc (k + r)) {A = S₊∙ (n k)} (sphereConnected (n k))))
      where
      arith : n k + n k ≡ k + h k
      arith = solveℕ!

    high-step : (k : ℕ) → high k ≃∙ Ω (high (suc k))
    high-step k = compEquiv∙ first (invEquiv∙ second)
      where
      middle = T.hLevelTrunc∙ (h k) (Ω (S₊∙ (n (suc k))))
      first : high k ≃∙ middle
      first = connectedTruncEquiv (h k) (fst (toSuspPointed (S₊∙ (n k)))) (stable k) ,
        cong T.∣_∣ₕ (snd (toSuspPointed (S₊∙ (n k))))
      second : Ω (high (suc k)) ≃∙ middle
      second = isoToEquiv (T.PathIdTruncIso (h k)) , transportRefl T.∣ refl ∣ₕ

    -- Prepend j loop spaces to the Freudenthal tail.
    spaces : ℕ → ℕ → Pointed₀
    spaces zero k = high k
    spaces (suc j) zero = Ω (spaces j zero)
    spaces (suc j) (suc k) = spaces j k

    step : (j k : ℕ) → spaces j k ≃∙ Ω (spaces j (suc k))
    step zero k = high-step k
    step (suc j) zero = idEquiv _ , refl
    step (suc j) (suc k) = step j k

    below : ℕ → Pointed₀
    below zero = spaces (2 + r) 0
    below (suc k) = Ω (below k)

  spectrum : OmegaSpectrum
  level spectrum (pos k) = spaces (2 + r) k
  level spectrum (negsuc k) = below (suc k)
  deloop spectrum (pos k) = step (2 + r) k
  deloop spectrum (negsuc zero) = idEquiv _ , refl
  deloop spectrum (negsuc (suc k)) = idEquiv _ , refl

  boundary : level spectrum (pos (suc r)) ≡ Ω (high 0)
  boundary = previous r
    where
    previous : (j : ℕ) → spaces (suc j) j ≡ Ω (high 0)
    previous zero = refl
    previous (suc j) = previous j

sphere≤ : ℕ → OmegaSpectrum
sphere≤ = Section.spectrum

-- Compare at the first stable sphere of the cutoff r, including when s < r.
-- The preceding level is its loop space. Using adjunction there preserves
-- the marked, unsuspended Hopf maps in degrees 1, 3 and 7.
module Compare (s r : ℕ) (le : s ≤ r) where
  private
    n = r + s
    h = 4 + (r + r)
    A = S₊∙ (suc r)
    B = S₊∙ (2 + r)
    H = Section.high r 0
    E = sphere≤ r

  finite : Group₀
  finite = π'Gr (suc n) B

  unit : B →∙ H
  unit = T.∣_∣ₕ , refl

  lower-unit : A →∙ Ω H
  lower-unit = Ω→ unit ∘∙ toSuspPointed A

  private
    conn : isConnectedFun h (fst unit)
    conn = elim.isConnectedPrecompose (fst unit) h
      (λ P → T.elim (λ x → P x .snd) , λ _ → refl)

    bij : BijectionIso finite (π'Gr (suc n) H)
    BijectionIso.fun bij = π'∘∙Hom (suc n) unit
    BijectionIso.inj bij = post-injective (suc n) unit
      (isConnectedFun≤ _ h (fst unit) (subst (_≤ h) (+-comm 2 (2 + n)) bound) conn)
      where
      bound : 4 + n ≤ h
      bound = ≤-+ˡ {k = 4} (≤-+ˡ {k = r} le)
    BijectionIso.surj bij = post-surjective (suc n) unit
      (isConnectedFun≤ _ h (fst unit) (subst (_≤ h) (+-comm 1 (2 + n)) bound) conn)
      where
      bound : 3 + n ≤ h
      bound = ≤-suc (≤-+ˡ {k = 3} (≤-+ˡ {k = r} le))

  truncate : GroupEquiv finite (π'Gr (suc n) H)
  truncate = BijectionIsoToGroupEquiv bij

  private
    -- The known additive adjoint for a suspension, followed by Ω of the unit.
    before : GroupHom finite (π'Gr n (Ω B))
    before = ST.map (botᵣ⁻ {A = A} (suc n)) , makeIsGroupHom
      (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
        (λ f g → cong ST.∣_∣₂ (hom-botᵣ⁻' {A = A} n f g)))

    after = compGroupHom before (π'∘∙Hom n (Ω→ unit))
    adj = isoToEquiv (ST.setTruncIso (invIso (ΩSuspAdjointIso {A = S₊∙ (suc n)} {B = H})))
    natural : (x : fst finite) → fst adj (fst (fst truncate) x) ≡ fst after x
    natural = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ a → Ω→∘ unit f (toSusp (S₊∙ (suc n)) a)))

    via-loop : GroupEquiv finite (π'Gr n (Ω H))
    via-loop = (fst after , subst isEquiv (funExt natural)
        (snd (compEquiv (fst truncate) adj))) , snd after

  read : GroupEquiv (πˢ s E) (π'Gr n (Ω H))
  read = subst (λ X → GroupEquiv (πˢ s E) (π'Gr n X))
    (Section.boundary r) (Read.as-maps E s r)

  bridge : GroupEquiv finite (πˢ s E)
  bridge = compGroupEquiv via-loop (invGroupEquiv read)

  stabilize : (S₊∙ (suc n) →∙ A) → fst (πˢ s E)
  stabilize f = fst (fst (invGroupEquiv read)) ST.∣ lower-unit ∘∙ f ∣₂

  abstract
    on-suspension : (f : S₊∙ (suc n) →∙ A) →
      fst (fst bridge) ST.∣ suspMap n f ∣₂ ≡ stabilize f
    on-suspension f = cong (fst (fst (invGroupEquiv read))) (cong ST.∣_∣₂
      (cong (Ω→ unit ∘∙_) (Iso.ret (botᵣIso {A = A} (suc n)) (toSuspPointed A ∘∙ f))
       ∙ sym (∘∙-assoc (Ω→ unit) (toSuspPointed A) f)))

    on-representative : (f : S₊∙ (2 + n) →∙ B) →
      fst (fst read) (fst (fst bridge) ST.∣ f ∣₂) ≡
      ST.∣ Ω→ unit ∘∙ botᵣ⁻ {A = A} (suc n) f ∣₂
    on-representative f = secEq (fst read) (fst after ST.∣ f ∣₂)

open import StableStems.Range using (module Stem)

-- Use the indexing of the finite-sphere tables. At stage k the cutoff
-- is r = k + s, and the sphere at the comparison level has dimension r+2.
from-stem : (s k : ℕ) → GroupEquiv (Stem.G s k) (πˢ s (sphere≤ (k + s)))
from-stem s k = subst
  (λ n → GroupEquiv (π'Gr (suc n) (S₊∙ (2 + (k + s)))) (πˢ s (sphere≤ (k + s))))
  (sym (+-assoc k s s)) (Compare.bridge s (k + s) (k , refl))

-- Clients use the comparison law below without reducing a whole tower
-- of suspension and loop equivalences during conversion.
abstract
  from-base : (s k : ℕ) → GroupEquiv (Stem.G s 0) (πˢ s (sphere≤ (k + s)))
  from-base s k = compGroupEquiv (Stem.stabilize s k) (from-stem s k)

  from-base-on-representative : (s k : ℕ) (f : Stem.Representative s 0) →
    fst (fst (from-base s k)) ST.∣ f ∣₂ ≡
    fst (fst (from-stem s k)) ST.∣ Stem.suspend s f k ∣₂
  from-base-on-representative s k f =
    cong (fst (fst (from-stem s k))) (Stem.on-representative s f k)

-- The same level also proves vanishing in all higher degrees.
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevel; isOfHLevelPlus; isOfHLevelRespectEquiv)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Homotopy.Loopspace using (Ω^_)
open import Cubical.Homotopy.Group.Base using (hLevΩ+)

above-cutoff : (s r : ℕ) → r < s → isContr (fst (πˢ s (sphere≤ r)))
above-cutoff s r (k , p) =
  isOfHLevelRespectEquiv 0 (invEquiv (fst (Read.at-level (sphere≤ r) s r)))
    (ST.isContr→isContrSetTrunc (pt loops , prop (pt loops)))
  where
  X = level (sphere≤ r) (pos (suc r))
  loops = (Ω^ suc (r + s)) X

  bound : isOfHLevel (3 + (r + r)) (typ X)
  bound = subst (λ Y → isOfHLevel (3 + (r + r)) (typ Y)) (sym (Section.boundary r))
    (T.isOfHLevelTrunc (4 + (r + r)) _ _)

  shift : k + (3 + (r + r)) ≡ suc (r + s) + 1
  shift = arith ∙ cong (λ j → suc (r + j) + 1) p
    where
    arith : k + (3 + (r + r)) ≡ suc (r + (k + suc r)) + 1
    arith = solveℕ!

  prop : isProp (typ loops)
  prop = hLevΩ+ {A = X} 1 (suc (r + s))
    (subst (λ j → isOfHLevel j (typ X)) shift (isOfHLevelPlus k bound))
