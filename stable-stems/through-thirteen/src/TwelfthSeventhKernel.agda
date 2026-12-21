{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthSeventhKernel where

-- For a class killed by E₆ the factor 240 removes the seventh-stem
-- boundary. All subsequent halvings take place in the kernel of E₆.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat using (ℕ; zero; suc; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupIso; GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MarkedSeventh using (seventh-stem)
open import ThreeByThree using (send)
open import SevenFibreHopf using (module Adj)
open import SevenRestriction using (encode; u; letter; one)
import LoopHopf
import SixthFibre
import JamesCupLift
import TwelfthLower
import TwelfthSixthColumn
open TwelfthLower.AtSix using (B; E₆)
open IsGroupHom

private
  module X = GroupStr (snd B)
  module Cup = JamesCupLift.At 4
  module L = LoopHopf.Between (S₊∙ 6) (S₊∙ 12)
  Z = π'Gr 18 (Ω (S₊∙ 13))
  module Target = Chart 239 Z (compGroupEquiv (seventh-stem 4)
    (GroupIso→GroupEquiv (invGroupIso (Adj.adj (S₊∙ 12) 18))))

  module On (h : Cup.James) (p : Cup.Agreement encode u h) where
    open SixthFibre.On h p using (module D; module G; module F)
    module Low = L.With h D.j (λ _ → refl) 17
    i = G.A→B 17
    g = G.fib→A 17
    d = F.B→fib 17

    abstract
      enter : (x : fst B) → isInKer E₆ x → isInKer i (pos 240 ℤ[ B ]· x)
      enter x q = homPresℤ· i x (pos 240)
        ∙ T.rec (S.squash₂ _ _) (λ { (v , t) → cong (pos 240 ℤ[ π'Gr 17 F.fib ]·_) (sym t)
          ∙ send {n = 240} d v (Target.period v) })
          (F.Ker-fib→A⊂Im-B→fib 17 (fst i x)
            (Low.lower x ∙ cong (fst (L.Source.down 17)) q ∙ pres1 (snd (L.Source.down 17))))

      halve : (x : fst B) → isInKer i x →
        T.∥ Σ[ v ∈ fst B ] isInKer i v × (pos 2 ℤ[ B ]· v ≡ x) ∥₁
      halve x q = T.rec T.squash₁ (λ { (v , t) → T.map
        (λ { (a , r) → fst g a , G.Im-fib→A⊂Ker-A→B 17 _ T.∣ a , refl ∣₁ ,
          sym (homPresℤ· g a (pos 2)) ∙ cong (fst g) r ∙ t })
        (TwelfthSixthColumn.At.halves h p v) }) (G.Ker-A→B⊂Im-fib→A 17 x q)

      lower : (x : fst B) → isInKer i x → isInKer E₆ x
      lower x q = Low.square x ∙ cong (fst (L.Source.up 17))
        (cong (fst Low.project) q ∙ pres1 (snd Low.project)) ∙ pres1 (snd (L.Source.up 17))

      root : (n : ℕ) (x : fst B) → isInKer i x →
        T.∥ Σ[ v ∈ fst B ] isInKer E₆ v × (pos (2 ^ n) ℤ[ B ]· v ≡ x) ∥₁
      root zero x q = T.∣ x , lower x q , X.·IdR _ ∣₁
      root (suc n) x q = T.rec T.squash₁ (λ { (v , t , r) → T.map
        (λ { (y , e , b) → y , e , multiply B y 2 (2 ^ n) ∙ cong (pos 2 ℤ[ B ]·_) b ∙ r })
        (root n v t) }) (halve x q)

abstract
  roots : (x : fst B) → isInKer E₆ x →
    T.∥ Σ[ v ∈ fst B ] isInKer E₆ v × (pos 512 ℤ[ B ]· v ≡ pos 240 ℤ[ B ]· x) ∥₁
  roots x q = T.rec T.squash₁ (λ { (h , p) → On.root h p 9 _ (On.enter h p x q) })
    (Cup.extension encode one u letter)
