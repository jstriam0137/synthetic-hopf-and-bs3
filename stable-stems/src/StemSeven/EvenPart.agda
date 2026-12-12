{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.EvenPart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; fiber)
open import Cubical.Data.Nat using (ℕ; suc; _·_; inj-·sm)
open import Cubical.Data.Nat.Mod using (<→mod≡id)
open import Cubical.Data.Nat.Order using (<-·ʳ)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone; fzero≠fone; toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.Cyclic120 as Cyclic
import StemThree.CyclicPower as Power

-- Removing two successive points shortens the half-sized interval by one.
private
  parity : (n : ℕ) (i : Fin (suc n · 2)) → Σ[ j ∈ Fin (suc n) ]
    ((fst j · 2 ≡ fst i) ⊎ (suc (fst j · 2) ≡ fst i))
  parity n (0 , _) = (0 , tt) , inl refl
  parity n (1 , _) = (0 , tt) , inr refl
  parity (suc n) (suc (suc i) , p) with parity n (i , p)
  ... | (j , q) , inl r = (suc j , q) , inl (cong suc (cong suc r))
  ... | (j , q) , inr r = (suc j , q) , inr (cong suc (cong suc r))

-- A proper subgroup containing every double in a cyclic group of order
-- 2m is cyclic of order m. A single lift of twice the generator suffices.
module Even (n : ℕ) (G D : Group₀) (e : GroupEquiv (ℤGroup/ (suc n · 2)) G)
  (l : GroupHom D G) (il : isInjective l)
  (doubles : (g : fst G) → isInIm l (pos 2 ℤ[ G ]· g)) (x : fst G) where
  private
    m = suc n
    module G = GroupStr (snd G)
    module D = GroupStr (snd D)
    module C = Cyclic.Chart (suc (n · 2)) G e
    open C using (generates) renaming (generator to g)
    open IsGroupHom
    mono : isMono l
    mono = isInjective→isMono l il

    unique : (y : fst G) → isProp (fiber (fst l) y)
    unique y (a , p) (b , q) = Σ≡Prop (λ _ → G.is-set _ _) (mono (p ∙ sym q))

    chosen : fiber (fst l) (pos 2 ℤ[ G ]· g)
    chosen = PT.rec (unique _) (λ z → z) (doubles g)
    a : fst D
    a = fst chosen

    power : ℕ → fst G
    power k = pos k ℤ[ G ]· g

    image : (k : ℕ) → fst l (pos k ℤ[ D ]· a) ≡ power (k · 2)
    image k = homPresℤ· l a (pos k) ∙ cong (pos k ℤ[ G ]·_) (snd chosen)
      ∙ sym (multiply G g k 2)

    period : pos m ℤ[ D ]· a ≡ D.1g
    period = mono (image m ∙ C.period g ∙ sym (pres1 (snd l)))
    module P = Power.Generated D a n period

    inject : isInjective P.hom
    inject (k , p) q = toℕ-injective {k = m} (inj-·sm {l = k} {m = 1} {n = 0}
      (sym (<→mod≡id (k · 2) (m · 2) (<-·ʳ {k = 1} (<ᵗ→< {n = k} {m = m} p)))
        ∙ C.detect (k · 2) (sym (image k) ∙ cong (fst l) q ∙ pres1 (snd l))))

    index = invEq (fst e)

    Outside = isInIm l x → Empty.⊥
    missing : Outside → isInIm l g → Empty.⊥
    missing out w = out (PT.map (λ { (d , p) → pos k ℤ[ D ]· d ,
      homPresℤ· l d (pos k) ∙ cong (pos k ℤ[ G ]·_) p ∙ generates x }) w)
      where k = fst (index x)

    -- If d and b differ by the generator then d b⁻¹ lifts the generator.
    difference : (d b : fst D) → fst l d ≡ g G.· fst l b → isInIm l g
    difference d b p = PT.∣ d D.· D.inv b , pres· (snd l) _ _
      ∙ cong₂ G._·_ p (presinv (snd l) b) ∙ sym (G.·Assoc _ _ _)
      ∙ cong (g G.·_) (G.·InvR _) ∙ G.·IdR g ∣₁

    -- Every even coordinate lifts along P. An odd coordinate in the
    -- subgroup would put the generator itself in the subgroup.
    preimage : Outside → (d : fst D) → isInIm P.hom d
    preimage out d with parity n (index (fst l d))
    ... | i , inl p = PT.∣ i , mono (image (fst i) ∙ cong power p ∙ generates (fst l d)) ∣₁
    ... | i , inr p = Empty.rec (missing out (difference d (P.map i)
      (sym (generates (fst l d)) ∙ cong power (sym p) ∙ cong (g G.·_) (sym (image (fst i))))))

    bij : Outside → BijectionIso (ℤGroup/ m) D
    BijectionIso.fun (bij p) = P.hom
    BijectionIso.inj (bij p) = inject
    BijectionIso.surj (bij p) = preimage p

  from-outside : (isInIm l x → Empty.⊥) → GroupEquiv (ℤGroup/ m) D
  from-outside p = BijectionIsoToGroupEquiv (bij p)

  -- The inclusion doubles coordinates. In particular it sends one
  -- to twice the marked generator whenever the subgroup is nontrivial.
  marked : (out : isInIm l x → Empty.⊥) (i : Fin m)
    → fst l (fst (fst (from-outside out)) i) ≡ pos (fst i · 2) ℤ[ G ]· fst (fst e) (1 , tt)
  marked out i = image (fst i)

  outside-nonzero : (isInIm l x → Empty.⊥) → pos m ℤ[ G ]· x ≡ G.1g → Empty.⊥
  outside-nonzero out h = let y , p = C.divide n 2 refl x h
    in out (subst (isInIm l) p (doubles y))

  Witness : Type₀
  Witness = Σ[ χ ∈ GroupHom G (ℤGroup/ 2) ]
    ((fst χ x ≡ fone) × ((d : fst D) → fst χ (fst l d) ≡ fzero))

  outside : PT.∥ Witness ∥₁ → isInIm l x → Empty.⊥
  outside = PT.rec2 Empty.isProp⊥ (λ { (χ , hit , vanish) (d , p) →
    fzero≠fone {k = 0} (sym (vanish d) ∙ cong (fst χ) p ∙ hit) })

  equivalence : PT.∥ Witness ∥₁ → GroupEquiv (ℤGroup/ m) D
  equivalence w = from-outside (outside w)

  nonzero : PT.∥ Witness ∥₁ → pos m ℤ[ G ]· x ≡ G.1g → Empty.⊥
  nonzero w = outside-nonzero (outside w)

module On = Even 119
