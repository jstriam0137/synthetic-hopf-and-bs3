{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreCyclic where

-- The two-cell complex on a suspended degree p. When the preceding
-- sphere group has no p-torsion, the bottom is a quotient by p.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_; _·_; ·-comm)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedFun≤)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Inverse)
open import StemSeven.CircleExponents using (Exponent)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import CellObstruction using (Degree)
open import LowMoore using (module Space)
import StemSeven.MooreCone as Cone
import MooreIncidence as M
import CyclicQuotient
open IsGroupHom

module Model (m p : ℕ) where
  module U = Space m p
  module L = M.Pair m (fst U.degree)
  module C = Cone.On (suc m) (fst L.g)
  open L public using (A; g)
  open C public using (Y)
  mark : Degree (suc m) g p
  mark = pos p , refl , U.suspended

  module At (j : ℕ) (r : 2 + j + 1 ≤ (2 + m + suc m)) (s : 3 + j + 1 ≤ (2 + m + suc m))
    (u : 1 ≤ ((m + suc m) ∸ j)) (v : 1 ≤ ((m + suc m) ∸ suc j)) where
    module B = L.At (suc j) r
    module D = L.At (2 + j) s
    open B public using (G; H; b)
    F = π'Gr (2 + j) A
    module Q = C.Q

    abstract
      high : (x : fst H) → isInKer B.r x → pos p ℤ[ H ]· x ≡ 1π' (2 + j)
      high x k = sym (M.Action.scale m j u g mark x) ∙ k

      mid : (x : fst F) → fst (Q.fib→A (2 + j)) (fst D.a x) ≡ pos p ℤ[ F ]· x
      mid x = sym (D.square x) ∙ M.Action.scale m (suc j) v g mark x

      kernel : (x : fst F) → isInKer b x → T.∥ Σ[ y ∈ fst F ] pos p ℤ[ F ]· y ≡ x ∥₁
      kernel x t = T.rec T.squash₁ (λ { (z , a) → T.map (λ { (y , c) →
          y , sym (mid y) ∙ cong (fst (Q.fib→A (2 + j))) c ∙ a })
          (post-surjective (2 + j) C.rim (isConnectedFun≤ _ _ _ s C.connected) z) })
        (Q.Ker-A→B⊂Im-fib→A (2 + j) x t)

      kill : (x : fst F) → isInKer b (pos p ℤ[ F ]· x)
      kill x = Q.Im-fib→A⊂Ker-A→B (2 + j) _ T.∣ fst D.a x , mid x ∣₁

      cover : (e : ℕ) → Inverse p e → Exponent e H → isSurjective b
      cover e i h x = T.map (λ { (v , t) → v , t ∙ GroupStr.·IdR (snd G) x })
        (B.lift-bottom 1 (λ y a → GroupStr.·IdR (snd H) y ∙ sym (snd i H y (high y a))
          ∙ cong (pos (fst i) ℤ[ H ]·_) (h y) ∙ rUnitℤ· H (pos (fst i))) x)

      next : (e : ℕ) → Exponent e (π'Gr (3 + j) A) → Exponent (p · e) D.G
      next e h = subst (λ k → Exponent k D.G) (·-comm e p)
        (D.bound e p (λ x → sym (homPresℤ· D.b x (pos e)) ∙ cong (fst D.b) (h x) ∙ pres1 (snd D.b))
          (λ y a → sym (M.Action.scale m (suc j) v g mark y) ∙ a))
