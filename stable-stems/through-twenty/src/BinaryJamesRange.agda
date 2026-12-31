{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryJamesRange where

-- Compare the incoming James boundary with suspension, at every
-- degree for which the comparison fibre is mod-two acyclic.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import ThreeByThree using (send; Period)

private module BinaryComparisonBound where
  -- A bounded group with 2-divisible kernel maps faithfully on
  -- dyadic torsion. This allows an exact sequence computed after
  -- comparison to give an upper bound before comparison.
  open import Cubical.Data.Nat using (ℕ; zero; suc; _·_; _^_)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
  open import StemThree.FiniteFamilyBound using (ImageBound; image-via)
  open import StemThree.GroupImageBound using (extension; kernel-read)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import RelativeMultiple using (Killed; Divisible)
  open import PrimaryVanishing using (Free)
  open import KernelLabels using (restricted)
  open import BinaryBounds using (Upper; Image)
  import BoundedDivision
  open IsGroupHom

  module At {G W : Group₀} (c : Comm G) (i : GroupHom G W)
    (halve : (x : fst G) → isInKer i x →
      T.∥ Σ[ y ∈ fst G ] isInKer i y × (pos 2 ℤ[ G ]· y ≡ x) ∥₁)
    (finite : T.∥ Σ[ k ∈ ℕ ] Killed (suc k) G ∥₁) where
    private
      module A = GroupStr (snd G)
      K = kerGroup i
      j : GroupHom K G
      j = fst , makeIsGroupHom (λ _ _ → refl)

      abstract
        divide : Divisible 2 K
        divide x = T.map (λ { (v , t , r) → (v , t) , kerGroup≡ i
          (homPresℤ· j (v , t) (pos 2) ∙ r) }) (halve (fst x) (snd x))

        free : Free 2 K
        free x t = T.rec (GroupStr.is-set (snd K) _ _) (λ { (k , p) →
          BoundedDivision.On.cancel 2 K divide k (λ v → kerGroup≡ i
            (homPresℤ· j v (pos (suc k)) ∙ p (fst v))) x t }) finite

        cancel : (r : ℕ) (x : fst K) → Period (2 ^ r) K x → x ≡ GroupStr.1g (snd K)
        cancel zero x t = sym (GroupStr.·IdR (snd K) x) ∙ t
        cancel (suc r) x t = cancel r x (free _ (sym (multiply K x 2 (2 ^ r)) ∙ t))

    abstract
      monic : (r : ℕ) → isMono (restricted c i r)
      monic r = isInjective→isMono (restricted c i r) (λ { (x , t) p →
        kerGroup≡ (Torsion.scale G c (2 ^ r)) (cong fst (cancel r (x , p)
          (kerGroup≡ i (homPresℤ· j (x , p) (pos (2 ^ r)) ∙ t)))) })

      bound : {H : Group₀} {L : Type₀} (f : GroupHom G H) (m n : ℕ)
        (g : L → fst W) → Image m c f →
        ((r : ℕ) (x : fst G) → Period (2 ^ r) G x → isInKer f x →
          T.∥ Σ[ v ∈ L ] g v ≡ fst i x ∥₁) →
        ImageBound n g → Upper {G} (m · n) c
      bound {H} f m n g image cover small r l x = T.map (λ { (v , t) → v , λ i j p →
        monic r (t i j p) })
        (extension (restricted c i r) q {m = m} {n = n} (image r)
          (image-via (kernel-read (restricted c i r) q) g (λ { ((u , s) , t) → cover r u s t }) small)
          l x)
        where
        q : GroupHom (Torsion.group G c (2 ^ r)) H
        q = restricted c f r

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _·_; _^_)
open import Cubical.HITs.Susp using (Susp∙)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import RelativeMultiple using (Killed)
open import LoopDetection using (Mod)
open import LoopHopf using (module Between)
open import FibreCohomology using (down)
import NineJamesDetection as Detection

open IsGroupHom

abstract
  below : (X : Pointed₀) (n k : ℕ) → Mod 2 X (k + n) → Mod 2 X n
  below X n zero h = h
  below X n (suc k) h = below X n k (λ A t → down A (k + n) (h A t))

module At (X Y : Pointed₀) (h : Between.James X Y) (j : X →∙ π'LES.fib h)
  (triangle : (x : typ X) → fst (fst j x) ≡ fst (Between.σ X Y) x)
  (n : ℕ) (c : isConnected 4 (typ (π'LES.fib j))) (high : Mod 2 (π'LES.fib j) (3 + n)) where
  module L = Between X Y
  module U = L.With h j triangle (2 + n)
  module F = U.F
  module G = π'LES j
  module A = L.Source (2 + n)
  module V = L.Target (3 + n)

  S = π'Gr (2 + n) X
  E = U.E
  i = G.A→B (2 + n)
  d = compGroupHom V.down (F.B→fib (2 + n))
  comm = π'-comm (suc n) {A = X}

  abstract
    divide : (x : fst S) → isInKer i x →
      T.∥ Σ[ y ∈ fst S ] isInKer i y × (pos 2 ℤ[ S ]· y ≡ x) ∥₁
    divide x r = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (u , w) → fst (G.fib→A (2 + n)) u , G.Im-fib→A⊂Ker-A→B (2 + n) _ T.∣ u , refl ∣₁ ,
        sym (homPresℤ· (G.fib→A (2 + n)) u (pos 2)) ∙ cong (fst (G.fib→A (2 + n))) w ∙ t })
        (Detection.For.halves G.fib c n high v) }) (G.Ker-A→B⊂Im-fib→A (2 + n) x r)

    previous : (x : fst S) → isInKer E x → isInIm d (fst i x)
    previous x t = T.map (λ { (v , q) → fst V.up v ,
      cong (fst (F.B→fib (2 + n))) (Iso.ret (fst V.adj) v) ∙ q })
      (F.Ker-fib→A⊂Im-B→fib (2 + n) (fst i x) (U.lower x
        ∙ cong (fst A.down) t ∙ pres1 (snd A.down)))

  module Count = BinaryComparisonBound.At comm i divide
