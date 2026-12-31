{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiniteCoefficientDetection where

-- A finite cover suffices for the top coefficient test. In the
-- earlier degrees the ordinary divisibility comparison is unchanged.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
import Cubical.Data.Unit
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Truncation using (setTruncTrunc2Iso)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr; π'Gr; π-comm; π'Gr≅πGr; GrIso-πΩ-π)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group; Group→AbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupIso; GroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; invGroupIso)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import FibreCohomology using (Acyclic; loop-space; between; down)
open import LoopDetection using (Mod; Killed; Comm)
open import FiniteSurjections using (Covered; via)
open import TripleCriterion using (higher)
open import PrimaryVanishing using (Free)
open import RelativeMultiple using (Divisible)
import MultipleDetection
import FirstDetection
import LoopMultiple
import AdditiveAdjunction
open IsGroupHom

Test : ℕ → Pointed₀ → ℕ → Type₁
Test m X n = (A : AbGroup ℓ-zero) → Killed m (AbGroup→Group A) →
  Covered (fst A) → Acyclic (typ X) A n

abstract
  forward : {G H : Group₀} (f : GroupIso G H) (m : ℕ) → Killed m G → Killed m H
  forward {H = H} f m k y = sym (cong (pos m ℤ[ H ]·_) (Iso.sec (fst f) y))
    ∙ sym (homPresℤ· (GroupIso→GroupHom f) _ (pos m))
    ∙ cong (Iso.fun (fst f)) (k _) ∙ pres1 (snd f)

  commute : {G H : Group₀} (f : GroupIso G H) → Comm G → Comm H
  commute {H = H} f c x y =
    let op = GroupStr._·_ (snd H)
        a = Iso.inv (fst f) x
        b = Iso.inv (fst f) y
        p = Iso.sec (fst f) x
        q = Iso.sec (fst f) y
    in cong₂ op (sym p) (sym q)
      ∙ sym (pres· (snd f) a b) ∙ cong (Iso.fun (fst f)) (c a b)
      ∙ pres· (snd f) b a ∙ cong₂ op q p

module By (m : ℕ) where
  abstract
    detect : (n : ℕ) (X : Pointed₀) → isConnected (2 + n) (typ X) → Comm (πGr n X)
      → Killed m (πGr n X) → Covered (fst (πGr n X)) → Test m X (suc n) → isContr (fst (πGr n X))
    detect zero X c ab k u a = isOfHLevelRetractFromIso 0 setTruncTrunc2Iso
      (isConnectedPath 2 (FirstDetection.On.detect X c ab (a (Group→AbGroup (πGr 0 X) ab) k u)) (pt X) (pt X))
    detect (suc n) X c ab k u a =
      isOfHLevelRetractFromIso 0 (invIso (fst (GrIso-πΩ-π {A = X} n)))
        (detect n (Ω X) (isConnectedPath (2 + n) c _ _) (commute e ab) (forward e m k)
          (via (isoToEquiv (fst e)) u)
          (λ A p h → loop-space X (isConnectedSubtr' n 3 c) A (suc n) (a A p h)))
      where
      e : GroupIso (πGr (suc n) X) (πGr n (Ω X))
      e = invGroupIso (GrIso-πΩ-π {A = X} n)

  module On (X : Pointed₀) (c : isConnected 4 (typ X)) where
    private module A = MultipleDetection.By.On m X c
    module L = A.L
    private
      sc = isConnectedPath 3 c (pt X) (pt X)
      conn : isConnected 2 (typ L.W)
      conn = isConnectedFunCancel' (fst (LoopMultiple.On.pow X m)) (λ _ → Cubical.Data.Unit.tt) 2
        (isConnected→isConnectedFun 3 sc)
        (isConnected→isConnectedFun 2 (isConnectedSubtr 2 1 sc)) refl

    abstract
      connected : (n : ℕ) → Mod m X (2 + n) → isConnected (2 + n) (typ L.W)
      connected zero _ = conn
      connected (suc n) a = higher L.W n (connected n (λ G h → down G (2 + n) (a G h))) (A.vanishing n a)

    module At (n : ℕ) (p : Free m (π'Gr (2 + n) X)) where
      j = 1 + n
      M = π'Gr j L.W
      H = π'Gr j (Ω X)
      d = L.Q.B→fib j
      E = AdditiveAdjunction.On.At.adj X j
      private
        i = L.Q.fib→A j
        f = GroupIso→GroupHom (invGroupIso E)
        z = π'Gr≅πGr j L.W

      abstract
        sur : isSurjective d
        sur x = L.Q.Ker-fib→A⊂Im-B→fib j x
          (sym (Iso.sec (fst E) _)
            ∙ cong (Iso.fun (fst E)) (p _
              (sym (homPresℤ· f (fst i x) (pos m))
                ∙ cong (fst f) (sym (L.action j (fst i x)) ∙ L.Q.Im-fib→A⊂Ker-A→B j _ T.∣ x , refl ∣₁)
                ∙ pres1 (snd f))) ∙ pres1 (snd E))

        kill : Killed m M
        kill x = T.rec (GroupStr.is-set (snd M) _ _) (λ { (v , t) →
          cong (pos m ℤ[ M ]·_) (sym t) ∙ sym (homPresℤ· d v (pos m))
          ∙ cong (fst d) (sym (L.action (suc j) v))
          ∙ L.Q.Im-A→B⊂Ker-B→fib j _ T.∣ v , refl ∣₁ }) (sur x)

        vanish : Mod m X (3 + n) → Test m X (4 + n) → Covered (fst M) → isContr (fst M)
        vanish a b h = isOfHLevelRetractFromIso 0 (fst z)
          (detect j L.W (connected j a) (π-comm n {A = L.W}) (forward z m kill)
            (via (isoToEquiv (fst z)) h)
            (λ G k u → let e = loop-space X (isConnectedSubtr 3 1 c) G (3 + n) (b G k u)
              in between (fst (LoopMultiple.On.pow X m)) sc G (2 + n) e e refl))

        divide : Mod m X (3 + n) → Test m X (4 + n) → Covered (fst M) → Divisible m (π'Gr (3 + n) X)
        divide a b h = L.At.divide j (vanish a b h)
