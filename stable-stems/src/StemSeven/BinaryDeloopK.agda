{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.BinaryDeloopK where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)

private
  module BinaryDeloop where
    -- Delooping a map on loop spaces given only preservation of products.
    -- The connectivity of three joined path torsors puts all further
    -- coherence outside the range of the target.
    open import Cubical.Foundations.HLevels using (isOfHLevel)
    open import Cubical.Foundations.Path using (compPath→Square; Square→compPath; compPathr-cancel)
    open import Cubical.Foundations.GroupoidLaws using (assoc; lUnit; rUnit; lCancel; doubleCompPath-elim')
    open import Cubical.Foundations.Isomorphism using (Iso; invIso)
    open import Cubical.Data.Sigma using (fiberProjIso)
    import Cubical.HITs.Join.Base as J
    open import Cubical.Homotopy.Connected
    open import HopfInvariantOne.Geometry.GaneaJoinConnectivity using (connected-join)
    import SyntheticGeometry.PathProjective as PP

    Preserves : {B C : Pointed₀} → (typ (Ω B) → typ (Ω C)) → Type₀
    Preserves u = (p q : _) → u (p ∙ q) ≡ u p ∙ u q

    module On (B C : Pointed₀) (n : ℕ) (conn : isConnected (suc n) (typ B))
      (level : isOfHLevel ((n + n) + n) (typ C)) (u : Ω B →∙ Ω C)
      (add : Preserves {B} {C} (fst u)) where
      private
        module P = PP.Projective (typ B) (pt B)
        b = pt B
        c = pt C
        g = fst u

        edge : {x : typ B} → (b ≡ x) → (b ≡ x) → c ≡ c
        edge p q = g (p ∙ sym q)

        triangle : {x : typ B} (p q r : b ≡ x) → edge p q ∙ edge q r ≡ edge p r
        triangle p q r = sym (add (p ∙ sym q) (q ∙ sym r))
          ∙ cong g (assoc (p ∙ sym q) q (sym r) ∙ cong (_∙ sym r) (compPathr-cancel q p))

        line : (x : typ B) → P.coordinates 1 x → typ C
        line x (J.inl p) = c
        line x (J.inr q) = c
        line x (J.push p q i) = edge p q i

        seam : (x : typ B) (t : P.coordinates 1 x) (r : b ≡ x) → line x t ≡ c
        seam x (J.inl p) r = edge p r
        seam x (J.inr q) r = edge q r
        seam x (J.push p q i) r = compPath→Square
          {p = edge p q} {q = refl} {r = edge p r} {s = edge q r}
          (triangle p q r ∙ rUnit (edge p r)) i

        plane : P.HP 2 → typ C
        plane (x , J.inl t) = line x t
        plane (x , J.inr r) = c
        plane (x , J.push t r i) = seam x t r i

        conn₂ : isConnectedFun ((n + n) + n) (P.classifier 2)
        conn₂ x = isConnectedRetractFromIso _ (invIso (fiberProjIso (typ B) (P.coordinates 2) x))
          (connected-join (n + n) n (connected-join n n paths paths) paths)
          where
          paths = isConnectedPath n conn b x

        comparison = elim.isIsoPrecompose (P.classifier 2) ((n + n) + n)
          (λ _ → typ C , level) conn₂
        f : typ B → typ C
        f = Iso.inv comparison plane
        agree : (x : typ B) (t : P.coordinates 1 x) → f x ≡ line x t
        agree x t = funExt⁻ (Iso.sec comparison plane) (x , J.inl t)

        path : (x : typ B) → (b ≡ x) → f x ≡ c
        path x p = agree x (J.inl p)
        e = path b refl
        end = agree b (J.inr refl)

        follow : (p : b ≡ b) → cong f p ∙ path b p ≡ e
        follow p = Square→compPath {p = cong f p} {q = refl} {r = e} {s = path b p}
          (λ i → path (p i) (λ j → p (i ∧ j))) ∙ sym (rUnit e)

        read : (p : b ≡ b) → path b p ∙ g p ≡ end
        read p = cong (path b p ∙_) (cong g (rUnit p))
          ∙ sym (Square→compPath {p = refl} {q = edge p refl} {r = path b p} {s = end}
              (λ i → agree b (J.push p refl i))) ∙ sym (lUnit end)

        orient : end ≡ e
        orient = sym (read refl) ∙ cong (e ∙_) (snd u) ∙ sym (rUnit e)

      deloop : B →∙ C
      deloop = f , e

      abstract
        loops : (p : b ≡ b) → fst (Ω→ deloop) p ≡ g p
        loops p = doubleCompPath-elim' (sym e) (cong f p) e
          ∙ cong (sym e ∙_) (cong (cong f p ∙_) (sym (read p ∙ orient))
            ∙ assoc (cong f p) (path b p) (g p) ∙ cong (_∙ g p) (follow p))
          ∙ assoc (sym e) e (g p) ∙ cong (_∙ g p) (lCancel e) ∙ sym (lUnit (g p))

open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties

Additive : (n : ℕ) (T : Pointed₀) → (coHomK-ptd n →∙ Ω T) → Type₀
Additive n T f = (x y : coHomK n) → fst f (x +ₖ y) ≡ fst f x ∙ fst f y

module On (n : ℕ) (T : Pointed₀)
  (level : isOfHLevel (((suc n) + (suc n)) + (suc n)) (typ T))
  (f : coHomK-ptd n →∙ Ω T) (add : Additive n T f) where
  private
    u : Ω (coHomK-ptd (suc n)) →∙ Ω T
    u = (λ p → fst f (ΩKn+1→Kn n p)) , cong (fst f) (ΩKn+1→Kn-refl n) ∙ snd f
    module D = BinaryDeloop.On (coHomK-ptd (suc n)) T (suc n) (isConnectedKn n) level u
      (λ p q → cong (fst f) (ΩKn+1→Kn-hom n p q) ∙ add _ _)
  opaque
    operation : coHomK-ptd (suc n) →∙ T
    operation = D.deloop

    loops : (x : coHomK n) → fst (Ω→ operation) (Kn→ΩKn+1 n x) ≡ fst f x
    loops x = D.loops (Kn→ΩKn+1 n x) ∙ cong (fst f) (Iso.ret (Iso-Kn-ΩKn+1 n) x)
