{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenFiveComparison where

-- The same fourth James column gives division by two in the
-- comparison kernel and excludes involutions one degree lower.
-- Thus every class of order dividing 16 on S⁹ has a boundary
-- which comes from S⁴.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (send; Period)
open import StemThree.TwoPrimaryReadout using (multiply)
open import FiveFibre using (James; Agreement)
open import FifteenFifthInclusion using (module L)
import FifthJamesHalves
import NineJamesDetection as Detection
import LoopCancellation
open IsGroupHom

A₄ = π'Gr 20 (S₊∙ 4)
B = π'Gr 22 (S₊∙ 9)
E₄ = suspMapπ'Hom {A = S₊∙ 4} 20

module On (h : James) (p : Agreement h) where
  private module J = FifthJamesHalves.On h p using (module F; module G; module I₀; high)

  private
    module V = L.Target 21
    module M = L.Source 20
  module U = L.With h J.I₀.j (λ _ → refl) 20 using (lower)
  i = J.G.A→B 20
  d = compGroupHom V.down (J.F.B→fib 20)

  private
    c = isConnectedSubtr 4 3 J.I₀.connected
    module C = LoopCancellation.For J.G.fib c 18 J.high using (cancel)
    W = π'Gr 19 J.G.fib

    abstract
      cancel : (x : fst W) → Period 16 W x → x ≡ 1π' 20
      cancel x t = C.cancel x (C.cancel (pos 2 ℤ[ W ]· x)
        (sym (multiply W x 2 2) ∙ C.cancel (pos 4 ℤ[ W ]· x)
          (sym (multiply W x 2 4) ∙ C.cancel (pos 8 ℤ[ W ]· x) (sym (multiply W x 2 8) ∙ t))))

  abstract
    divide : (x : fst A₄) → isInKer i x →
      T.∥ Σ[ y ∈ fst A₄ ] isInKer i y × (pos 2 ℤ[ A₄ ]· y ≡ x) ∥₁
    divide x r = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (u , w) → fst (J.G.fib→A 20) u , J.G.Im-fib→A⊂Ker-A→B 20 _ T.∣ u , refl ∣₁ ,
        sym (homPresℤ· (J.G.fib→A 20) u (pos 2)) ∙ cong (fst (J.G.fib→A 20)) w ∙ t })
        (Detection.For.halves J.G.fib c 18 J.high v) }) (J.G.Ker-A→B⊂Im-fib→A 20 x r)

    previous : (x : fst A₄) → isInKer E₄ x → isInIm d (fst i x)
    previous x t = T.map (λ { (v , q) → fst V.up v ,
      cong (fst (J.F.B→fib 20)) (Iso.ret (fst V.adj) v) ∙ q })
      (J.F.Ker-fib→A⊂Im-B→fib 20 (fst i x) (U.lower x
        ∙ cong (fst M.down) t ∙ pres1 (snd M.down)))

    lifts : (x : fst B) → Period 16 B x → isInIm i (fst d x)
    lifts x t = J.G.Ker-B→fib⊂Im-A→B 19 _ (cancel _ (send {n = 16} (compGroupHom d (J.G.B→fib 19)) x t))
