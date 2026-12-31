{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirdPlaneApplication where

-- Apply the order-eight boundary criterion and the two finite kernel
-- counts without choosing a comparison between the James fibre and S².
-- Only the James map itself is fixed.

import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module BinaryJamesPlane where
  -- Read off a binary plane from an exact chain H, δ, p. A square
  -- for multiplication by two compares the fibre with the known group
  -- of exponent twelve. The other group has exponent twenty-four.

  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import SevenSplit using (C₂)

  private module OrderedBinaryTransition where
    -- Enumerations through two successive exactness tests. With source
    -- orders 16 and 32 and a two-element final image, the first kernel
    -- has eight elements and the next has four. An exponent-two group
    -- appearing there receives a basis by finite search.

    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv; invEq; retEq)
    open import Cubical.Data.Sum.Base as Sum using (_⊎_)
    open import Cubical.Data.Sigma using (Σ≡Prop)
    open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
    open import Cubical.Data.Fin.Properties using (discreteFin)
    open import Cubical.Relation.Nullary using (¬_; EquivPresDiscrete)
    import Cubical.Data.Empty as Empty
    open import Cubical.Functions.Embedding using (injEmbedding)
    open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv; isSurjection)
    open import Cubical.Algebra.Group.MorphismProperties using (isSetKer; isSetIm; isInjective→isMono)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
    open import StemSeven.TorsionTransfer using (Comm)
    open import StemThree.CyclicPower using (module Generated)
    open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
    open import ThreeByThree using (Period)
    open import FiniteBinaryAxes using (module Find; module Add; module Full)
    open import OrderedFiniteKernel using (module FromImage)
    open IsGroupHom

    module Plane {G : Group₀} (c : Comm G) (two : (x : fst G) → Period 2 G x)
      (table : Fin 4 ≃ fst G) where
      private
        module V = GroupStr (snd G)
        module Start = Find (EquivPresDiscrete table discreteFin) 1 4 (2 , refl)
          (λ _ → V.1g) (fst table)
          (λ {u} {v} p → sym (retEq table u) ∙ cong (invEq table) p ∙ retEq table v) using (outside)
        x = fst table (fst Start.outside)
        i = Generated.hom G x 1 (two x)
        mono : isInjective i
        mono k = ℤ/2-elim {A = λ b → isInKer i b → b ≡ fzero} (λ _ → refl)
          (λ p → Empty.rec (snd Start.outside (fzero , sym p ∙ V.·IdR _))) k
        module Pair = Add c two 4 table 2 (idEquiv _) (1 , refl) i mono using (hom; indices; injective)

      abstract
        chart : GroupEquiv (DirProd C₂ C₂) G
        chart = Full.chart 4 Pair.indices (equivalence-bound table (fin-bound 4)) Pair.hom Pair.injective

    module Last {A B : Group₀} (q : GroupHom A B) (a : Fin 16 ≃ fst A) (z : fst B)
      (live : ¬ (z ≡ GroupStr.1g (snd B))) (hit : isInIm q z)
      (cases : (v : fst A) → T.∥ isInKer q v ⊎ (fst q v ≡ z) ∥₁) where
      private
        axis : Fin 2 → Im q
        axis (0 , _) = _ , T.∣ GroupStr.1g (snd A) , pres1 (snd q) ∣₁
        axis (1 , _) = z , hit
        axis (2 , ())
        inj : {i j : Fin 2} → axis i ≡ axis j → i ≡ j
        inj {0 , _} {0 , _} _ = refl
        inj {0 , _} {1 , _} p = Empty.rec (live (sym (cong fst p)))
        inj {1 , _} {0 , _} p = Empty.rec (live (cong fst p))
        inj {1 , _} {1 , _} _ = refl
        inj {2 , ()}
        inj {_} {2 , ()}
        onto : isSurjection axis
        onto (y , t) = T.rec T.squash₁ (λ { (v , e) → T.map
          (Sum.rec (λ r → fzero , Σ≡Prop (λ _ → T.squash₁) (sym r ∙ e))
            (λ r → fone , Σ≡Prop (λ _ → T.squash₁) (sym r ∙ e))) (cases v) }) t
      abstract
        table : Fin 8 ≃ Ker q
        table = FromImage.table q 7 1 a T.∣ axis ,
          isEmbedding×isSurjection→isEquiv (injEmbedding (isSetIm q) inj , onto) ∣₁

    module Step {A B C D : Group₀} (q : GroupHom A B) (d : GroupHom C D) (j : GroupHom A D)
      (mono : isInjective j)
      (over : (x : fst A) → isInKer q x → isInIm d (fst j x))
      (under : (y : fst C) → T.∥ Σ[ x ∈ Ker q ] fst j (fst x) ≡ fst d y ∥₁) where
      private
        include : Ker q → Im d
        include (x , t) = fst j x , over x t
        inject : {x y : Ker q} → include x ≡ include y → x ≡ y
        inject t = kerGroup≡ q (isInjective→isMono j mono (cong fst t))
        surject : isSurjection include
        surject (u , t) = T.rec T.squash₁ (λ { (y , e) →
          T.map (λ { (x , r) → x , Σ≡Prop (λ _ → T.squash₁) (r ∙ e) }) (under y) }) t
      abstract
        image : Fin 8 ≃ Ker q → Fin 8 ≃ Im d
        image a = compEquiv a
          (include , isEmbedding×isSurjection→isEquiv (injEmbedding (isSetIm d) inject , surject))

    module First {G C D : Group₀} (h : GroupHom G C) (d : GroupHom C D)
      (mono : isInjective h) (zero : (x : fst G) → isInKer d (fst h x))
      (ker : (y : fst C) → isInKer d y → isInIm h y) where
      private
        include : fst G → Ker d
        include x = fst h x , zero x
        inject : {x y : fst G} → include x ≡ include y → x ≡ y
        inject t = isInjective→isMono h mono (cong fst t)
        surject : isSurjection include
        surject (x , p) = T.map (λ { (y , e) → y , kerGroup≡ d e }) (ker x p)
      abstract
        table : Fin 4 ≃ Ker d → Fin 4 ≃ fst G
        table a = compEquiv a (invEquiv (include ,
          isEmbedding×isSurjection→isEquiv (injEmbedding (isSetKer d) inject , surject)))

  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Equiv using (_≃_)
  open import Cubical.Data.Sum.Base using (_⊎_)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (Comm; inverse; module Torsion)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import MultipleLift using (Divides)
  open import PrimeTransfer using (Reduced; module Along)
  open import TorsionLifts using (combine; lift)
  module Order = OrderedBinaryTransition using (module First; module Last; module Plane; module Step)
  open import OrderedFiniteKernel using (module FromImage)
  open IsGroupHom

  module At {G B D Y A : Group₀} (cg : Comm G) (cb : Comm B) (cd : Comm D) (ca : Comm A)
    (H : GroupHom G B) (δ : GroupHom B D) (p : GroupHom D Y) (q : GroupHom A Y)
    {P : Type₀} (enough : T.∥ P ∥₁) (j : P → GroupHom A D)
    (read : (u : P) (x : fst A) → fst p (fst (j u) x) ≡ fst q x)
    (image : (x : fst G) → isInKer δ (fst H x))
    (kernel : (v : fst B) → isInKer δ v → isInIm H v)
    (boundary : (v : fst B) → isInKer p (fst δ v))
    (exact : (x : fst D) → isInKer p x → isInIm δ x)
    (square : (u : P) → Divides 2 (j u)) (mono : isInjective H) (two : (x : fst G) → Period 2 B (fst H x))
    (twelve : (x : fst A) → Period 12 A x) (twenty-four : (v : fst B) → Period 24 B v) where

    module U = Torsion A ca 4 using (group; scale)
    module V = Torsion B cb 8 using (group; scale)
    private
      module X = GroupStr (snd A)
      module Z = GroupStr (snd G)
      module W = GroupStr (snd D)
      forgetA : GroupHom U.group A
      forgetA = fst , makeIsGroupHom (λ _ _ → refl)
      forgetB : GroupHom V.group B
      forgetB = fst , makeIsGroupHom (λ _ _ → refl)

      abstract
        three : (x : fst A) → Period 3 A (fst U.scale x)
        three x = sym (multiply A x 3 4) ∙ twelve x
        small : Reduced 4 A
        small x t = sym (snd (inverse 4 3 3 2 refl) A (fst U.scale x) t)
          ∙ cong (pos 3 ℤ[ A ]·_) (three x) ∙ rUnitℤ· A (pos 3)
        reduce : (x : fst A) → Period 8 A x → Period 4 A x
        reduce x t = sym (snd (inverse 2 3 1 1 refl) A (fst U.scale x) (sym (multiply A x 2 4) ∙ t))
          ∙ X.·IdR _ ∙ three x
        short : (x : fst G) → Period 8 B (fst H x)
        short x = multiply B _ 4 2 ∙ cong (pos 4 ℤ[ B ]·_) (two x) ∙ rUnitℤ· B (pos 4)
      d = compGroupHom forgetB δ
      h : GroupHom G V.group
      h = (λ x → fst H x , short x) , makeIsGroupHom (λ x y → kerGroup≡ V.scale (pres· (snd H) x y))

    line = compGroupHom forgetA q

    private
      module With (u : P) where
        j' = j u
        i = compGroupHom forgetA j'
        module Compare = Along 4 ca cd j' (combine j' 2 2 (square u) (square u)) small using (reflect)
        abstract
          eight : Divides 8 j'
          eight = combine j' 2 4 (square u) (combine j' 2 2 (square u) (square u))

        abstract
          inject : isInjective i
          inject (x , t) p = kerGroup≡ U.scale (Compare.reflect x t p)

          over : (x : fst U.group) → isInKer line x → isInIm d (fst i x)
          over (x , t) e = T.map (λ { (v , r) → (pos 9 ℤ[ B ]· v ,
              sym (multiply B v 8 9) ∙ multiply B v 3 24
              ∙ cong (pos 3 ℤ[ B ]·_) (twenty-four v) ∙ rUnitℤ· B (pos 3)) ,
              homPresℤ· δ v (pos 9) ∙ cong (pos 9 ℤ[ D ]·_) r
              ∙ sym (homPresℤ· j' x (pos 9))
              ∙ cong (fst j') (cong (x X.·_) (multiply A x 2 4 ∙ cong (pos 2 ℤ[ A ]·_) t
                ∙ rUnitℤ· A (pos 2)) ∙ X.·IdR _) })
            (exact (fst j' x) (read u x ∙ e))

          under : (y : fst V.group) → T.∥ Σ[ x ∈ Ker line ] fst i (fst x) ≡ fst d y ∥₁
          under (v , t) = T.map (λ { (x , a , b) →
            ((x , reduce x a) , sym (read u x) ∙ cong (fst p) b ∙ boundary v) , b })
            (lift j' 8 eight (fst δ v) (send {n = 8} δ v t))

        module Middle = Order.Step line d i inject over under
      module First = Order.First h d (λ x t → mono x (cong fst t)) image
        (λ v t → T.map (λ { (x , e) → x , kerGroup≡ V.scale e }) (kernel (fst v) t)) using (table)

    abstract
      exponent : (x : fst G) → Period 2 G x
      exponent x = mono _ (homPresℤ· H x (pos 2) ∙ two x)

      chart : Fin 16 ≃ fst U.group → Fin 32 ≃ fst V.group →
        (z : fst Y) → ¬ (z ≡ GroupStr.1g (snd Y)) → isInIm line z →
        ((x : fst A) → T.∥ isInKer q x ⊎ (fst q x ≡ z) ∥₁) →
        GroupEquiv (DirProd C₂ C₂) G
      chart a b z live hit cases = Order.Plane.chart cg exponent
        (First.table (FromImage.table d 3 7 b
          (T.map (λ u → With.Middle.image u (Order.Last.table line a z live hit (λ v → cases (fst v)))) enough)))

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Nat using (ℕ; _^_; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import SplitKernel using (Klein)
open import LoopDetection using (Mod)
open import OrderedEHP using (module L)
open import ThirdBoundaryCriterion using (X; G; B; c; Chart)
open import PrimeTransfer using (Reduced)
import OrderedEHP
import ThirdBoundaryCriterion as Test
import ShortLongKernel as Short

module At (h : L.James) (P : Type₀) (exists : T.∥ P ∥₁)
  (j : P → S₊∙ 2 →∙ π'LES.fib h)
  (tri : (u : P) (x : typ (S₊∙ 2)) → fst (fst (j u) x) ≡ fst (toSuspPointed (S₊∙ 2)) x)
  (connected : (u : P) → isConnected 4 (typ (π'LES.fib (j u))))
  (low : (u : P) → Mod 2 (π'LES.fib (j u)) 21)
  (high : (u : P) → Mod 2 (π'LES.fib (j u)) 22)
  (e : GroupEquiv (π'Gr 20 (S₊∙ 3)) (π'Gr 20 (S₊∙ 2)))
  (e' : GroupEquiv X (π'Gr 21 (S₊∙ 2))) where

  module Entry = OrderedEHP.At h 18
  module Next = OrderedEHP.At h 19
  module A = Entry.Via e
  module R = Next.Via e' using (q)
  q = R.q
  module U = Torsion Entry.A (π'-comm 19 {A = S₊∙ 3}) 4
  module V = Torsion Entry.B (π'-comm 21 {A = S₊∙ 5}) 8
  ShortAxis = T.∥ Σ[ b ∈ Chart ] isInKer q (fst (fst (fst b) Short.a)) ∥₁
  Finite : Group₀ → Type₀
  Finite Z = T.∥ Σ[ n ∈ ℕ ] ((x : fst Z) → Period (suc n) Z x) ∥₁
  module Via (u : P) = A.With (j u) (tri u)
  module Upper (u : P) = Test.At h (j u) (tri u) (connected u) (high u) e'

  module From (two : (x : fst G) → Period 2 Entry.B (fst Entry.H x))
    (above : (x : fst Next.G) → Period 2 B (fst Next.H x))
    (eta : (x : fst X) → Period 2 G (fst q x))
    (short : ShortAxis) (v : fst B) (order : Period 8 B v) (large : ¬ Period 4 B v)
    (period : (k : ℕ) (x : fst X) → Period (2 ^ k) X x → Period 4 X x)
    (reduced : Reduced 8 B)
    (lower-bound : Finite X) (upper-bound : Finite B)
    (binary : (x : fst G) → T.∥ Σ[ r ∈ ℕ ] Period (2 ^ r) G x ∥₁)
    (twelve : (x : fst Entry.A) → Period 12 Entry.A x)
    (twenty-four : (x : fst Entry.B) → Period 24 Entry.B x) where
    private
      module Death = Short.Extend c q eta (λ x t → period 4 x (multiply X x 4 4 ∙ t)) using (kills)
      module Long (u : P) = Upper.From u above v order large (period 3)

    abstract
      vanishing : (x : fst X) → isInKer q x
      vanishing x = T.rec2 (ST.squash₂ _ _) (λ { (a , t) (u , l , z) →
        Death.kills lower-bound a t u l z x }) short (T.rec T.squash₁ Long.long exists)

      inject : isInjective Entry.H
      inject = T.rec (isPropIsInjective Entry.H)
        (λ u → Upper.Given.mono u vanishing reduced upper-bound binary) exists

    private
      module Calculate = BinaryJamesPlane.At (π'-comm 21 {A = S₊∙ 3}) (π'-comm 21 {A = S₊∙ 5})
        (π'-comm 19 {A = Entry.F.fib}) (π'-comm 19 {A = S₊∙ 3})
        Entry.H Entry.δ Entry.p A.q exists Via.i Via.read
        Entry.image Entry.kernel Entry.boundary Entry.exact
        (λ u → Via.divide u (connected u) (low u)) inject two twelve twenty-four using (chart; exponent)

    abstract
      exponent : (x : fst G) → Period 2 G x
      exponent = Calculate.exponent

      chart : Fin 16 ≃ fst U.group → Fin 32 ≃ fst V.group →
        (z : fst X) → ¬ (z ≡ 1π' 22) →
        (w : fst Entry.A) → Period 2 Entry.A w → fst A.q w ≡ z →
        ((x : fst Entry.A) → T.∥ isInKer A.q x ⊎ (fst A.q x ≡ z) ∥₁) →
        GroupEquiv Klein G
      chart a b z alive w t r = Calculate.chart a b z alive
        T.∣ (w , multiply Entry.A w 2 2 ∙ cong (pos 2 ℤ[ Entry.A ]·_) t ∙ rUnitℤ· Entry.A (pos 2)) , r ∣₁
