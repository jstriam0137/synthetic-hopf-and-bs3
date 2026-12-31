{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SuspensionMoore where

-- The cone of the pinch double. Excision identifies its lower edge
-- with the original doubling map, in the same range in which suspension
-- is invertible. This gives both a period bound and a division test.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc; +-zero)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; suc-≤-suc; ≤-sucℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout using (cofib∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import HopfInvariantOne.Serre.HomotopyVanishing using (connected-homotopy-contractible)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as BM
open import FiniteApproximations using (point; pushout; FiniteType)
open import FiniteTowerSpaces using (susp)
import SuspensionDoubling as Double
open import BinaryHurewicz using (module Doubling)
open IsGroupHom

private
  next : (r : ℕ) → r + 1 ≡ suc r
  next r = +-suc r zero ∙ cong suc (+-zero r)

module At (n : ℕ) (X : Pointed₀) (c : isConnected (3 + n) (typ X)) where
  private module D = Double.At X using (module Stable; S; double; on-spheres)
  module Freudenthal = D.Stable (suc n) c using (bound; onto; stable)
  open D using (S; double)
  C = cofib∙ (fst double)
  limit = Freudenthal.bound

  private
    module J = BM.Cogap double using (module Connectivity; cogap; quotient)
    module E = π'LES J.quotient

  abstract
    sc : isConnected (4 + n) (typ S)
    sc = isConnectedSusp (3 + n) c

    dc : isConnectedFun (3 + n) (fst double)
    dc = isConnectedFunCancel' (fst double) (λ _ → tt) (3 + n)
      (isConnected→isConnectedFun (4 + n) sc)
      (isConnected→isConnectedFun (3 + n) (isConnectedSubtr (3 + n) 1 sc))

    connected : isConnected (4 + n) (typ C)
    connected = isConnectedCofib (2 + n) dc

    finite : FiniteType (typ X) → FiniteType (typ C)
    finite small k = pushout (λ _ → tt) (fst double) (susp (small k)) T.∣ point ∣₁ (susp (small k))

  private
    module Exc = J.Connectivity (3 + n) (2 + n) sc dc using (cogap-connected)
    cross = λ (r : ℕ) → π'∘∙Hom r J.cogap
    fold = λ (r : ℕ) → π'∘∙Hom r double

    onto : (r : ℕ) → suc r + 1 ≤ suc limit → isSurjective (cross r)
    onto r h = post-surjective r J.cogap (isConnectedFun≤ _ _ _ h Exc.cogap-connected)

    edge : ((fst , refl) ∘∙ J.cogap) ≡ double
    edge = ΣPathP (refl , sym (rUnit (snd double)))

    compare : (r : ℕ) (x : π' (suc r) S) → fst (E.fib→A r) (fst (cross r) x) ≡ fst (fold r) x
    compare r = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong ST.∣_∣₂ (sym (∘∙-assoc (fst , refl) J.cogap g) ∙ cong (_∘∙ g) edge)

    read : (r : ℕ) → suc r + 1 ≤ limit → (x : π' (2 + r) S) →
      fst (E.fib→A (suc r)) (fst (cross (suc r)) x) ≡ ·π' (suc r) x x
    read r h x = compare (suc r) x ∙ D.on-spheres r (Freudenthal.onto r h) x

    annihilate : (r : ℕ) → suc r + 1 ≤ limit → (x : π' (2 + r) S) →
      isInKer (E.A→B (suc r)) (·π' (suc r) x x)
    annihilate r h x = E.Im-fib→A⊂Ker-A→B (suc r) _ T.∣ _ , read r h x ∣₁

    kernel : (r : ℕ) → suc r + 1 ≤ limit → (x : π' (2 + r) E.fib) →
      isInKer (E.fib→A (suc r)) x → ·π' (suc r) x x ≡ GroupStr.1g (snd (π'Gr (suc r) E.fib))
    kernel r h x p = T.rec (ST.squash₂ _ _) (λ { (z , e) →
      cong₂ (·π' (suc r)) (sym e) (sym e) ∙ sym (pres· (snd f) z z)
        ∙ cong (fst f) (sym (read r h z) ∙ cong (fst (E.fib→A (suc r))) e ∙ p)
        ∙ pres1 (snd f) }) (onto (suc r) (suc-≤-suc h) x)
      where f = cross (suc r)

    four : (r : ℕ) → suc (suc r) + 1 ≤ limit → (x : π' (3 + r) C) →
      let y = ·π' (2 + r) x x in ·π' (2 + r) y y ≡ GroupStr.1g (snd (π'Gr (2 + r) C))
    four r h x = T.rec (ST.squash₂ _ _) (λ { (z , e) →
      cong₂ (·π' (2 + r)) (sym e) (sym e) ∙ sym (pres· (snd (E.A→B (2 + r))) z z)
        ∙ annihilate (suc r) h z }) (E.Ker-B→fib⊂Im-A→B (suc r) _
          (pres· (snd (E.B→fib (suc r))) x x ∙ kernel r (≤-trans ≤-sucℕ h) _
            (E.Im-B→fib⊂Ker-fib→A (suc r) _ T.∣ x , refl ∣₁)))

  abstract
    period : (r : ℕ) → suc r + 1 ≤ limit → Doubling.Exponent (πAb r C) 2
    period zero _ x = isContr→isProp
      (connected-homotopy-contractible C 2 (isConnectedSubtr' n 4 connected)) _ _
    period (suc r) h x =
      let
        _∙g_ = GroupStr._·_ (snd (πGr (2 + r) C))
        e = π'Gr≅πGr (2 + r) C
        z = Iso.inv (fst e) x
        q = sym (Iso.sec (fst e) x)
        p = cong₂ _∙g_ q q ∙ sym (pres· (snd e) z z)
      in cong₂ _∙g_ p p ∙ sym (pres· (snd e) _ _)
        ∙ cong (Iso.fun (fst e)) (four r h z) ∙ pres1 (snd e)

    in-range : (r : ℕ) → 3 + r ≤ limit → Doubling.Exponent (πAb r C) 2
    in-range r h = period r (subst (_≤ limit) (cong suc (sym (next r))) (≤-trans ≤-sucℕ h))

    halve : (r : ℕ) → 3 + r ≤ limit → isContr (π (2 + r) C) →
      (x : π' (suc r) X) → T.∥ Σ[ y ∈ π' (suc r) X ] ·π' r y y ≡ x ∥₁
    halve r h vanish x = T.rec T.squash₁ (λ { (v , p) →
      T.map (λ { (w , q) → half w (sym (read r hr w) ∙ cong (fst (E.fib→A (suc r))) q ∙ p) })
        (onto (suc r) (suc-≤-suc hr) v) })
      (E.Ker-A→B⊂Im-fib→A (suc r) (fst (fst e) x) null)
      where
      hr : suc r + 1 ≤ limit
      hr = subst (_≤ limit) (cong suc (sym (next r))) (≤-trans ≤-sucℕ h)

      e : GroupEquiv (π'Gr r X) (π'Gr (suc r) S)
      e = Freudenthal.stable r (subst (_≤ limit)
        (cong suc (sym (+-suc r 1 ∙ cong suc (next r)))) h)

      null : isInKer (E.A→B (suc r)) (fst (fst e) x)
      null = let i = fst (π'Gr≅πGr (suc r) C) in
        sym (Iso.ret i _) ∙ cong (Iso.inv i) (isContr→isProp vanish _ _) ∙ Iso.ret i _

      half : (w : π' (2 + r) S) → ·π' (suc r) w w ≡ fst (fst e) x →
        Σ[ y ∈ π' (suc r) X ] ·π' r y y ≡ x
      half w p = let y = invEq (fst e) w in y , sym (retEq (fst e) _)
        ∙ cong (invEq (fst e)) (pres· (snd e) y y ∙ cong₂ (·π' (suc r))
            (secEq (fst e) w) (secEq (fst e) w) ∙ p) ∙ retEq (fst e) _

    -- One degree more in the same cone gives cancellation of two.
    -- The comparison with the fibre is now used injectively.
    cancel : (r : ℕ) → 3 + r ≤ limit → isContr (π (3 + r) C) →
      (x : π' (suc r) X) → ·π' r x x ≡ 1π' (suc r) → x ≡ 1π' (suc r)
    cancel r h vanish x dx = sym (retEq (fst e) x)
      ∙ cong (invEq (fst e)) (mono _ (fibre-zero _ (read r hr (fst (fst e) x)
        ∙ sym (pres· (snd e) x x) ∙ cong (fst (fst e)) dx ∙ pres1 (snd e)))
        ∙ sym (pres1 (snd e))) ∙ retEq (fst e) _
      where
      hr : suc r + 1 ≤ limit
      hr = subst (_≤ limit) (cong suc (sym (next r))) (≤-trans ≤-sucℕ h)

      edge-bound : suc r + 2 ≤ limit
      edge-bound = subst (_≤ limit) (cong suc (sym (+-suc r 1 ∙ cong suc (next r)))) h

      e : GroupEquiv (π'Gr r X) (π'Gr (suc r) S)
      e = Freudenthal.stable r edge-bound

      mono : isInjective (cross (suc r))
      mono = post-injective (suc r) J.cogap
        (isConnectedFun≤ _ _ _ (suc-≤-suc edge-bound) Exc.cogap-connected)

      fibre-zero : isInjective (E.fib→A (suc r))
      fibre-zero y p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
        ∙ cong (fst (E.B→fib (suc r))) (trivial v) ∙ pres1 (snd (E.B→fib (suc r))) })
        (E.Ker-fib→A⊂Im-B→fib (suc r) y p)
        where
        trivial : (v : π' (3 + r) C) → v ≡ 1π' (3 + r)
        trivial v = let i = fst (π'Gr≅πGr (2 + r) C) in
          sym (Iso.ret i v) ∙ cong (Iso.inv i) (isContr→isProp vanish _ _) ∙ Iso.ret i _
